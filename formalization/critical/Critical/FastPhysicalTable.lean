import Critical.FastGridRegular
import Critical.FastTableEndpoints
import Critical.FastCharged

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastPhysicalTableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem gap_at_right {b : ℕ} (hl : b < s.grid.k) (hx : Inside N x)
    (h : ‖kinetic x‖ ≤ β/1024) {a : Coordinates.Kinetic} (ha : ‖a‖ ≤ β/1024) :
    Meter.Safe (s.gridPhase b x) (s.grid.t (b+1)) a (s.grid.t (b+1)/(β/2)) := by
  let r := s.room_end hx h
  have hn : matrixCube r.data.G (β/1024) := by rw [r.point_eq.2.2]; exact cube x h
  have hb : β ≤ 1 := by linarith only [q.short]
  rw [r.gridPhase_eq]
  refine Meter.safe_of_lower (s.grid.pos _) q.beta hb s.step r.cube hn ha ?_
  exact fun z => (r.stages le_rfl (restore W z) b hl).2

def physicalTable (v : Gauge W φ m B (scale j)) (p z : Record.Box)
    (c : ℝ → ℝ) (k i : ℕ) (u : ℝ) : Meter.Table (ℕ → Ω) where
  n := v.grid.k
  t := v.grid.t
  time := v.grid.logPoint
  d b := v.samplesAt b p z c k i u
  P b := Meter.pulse (v.samplesAt b p z c k i) (v.grid.t b) (anchor p z k i) u

theorem table_valid (v : Gauge W φ m B (scale j))
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ L : ℝ≥0, LipschitzWith L c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T)) (hi : i < k)
    (hu : u ∈ Ioo (0:ℝ) 1) :
    Meter.Table.Valid (v.physicalTable p z c k i u) (anchor p z k i) := by
  refine ⟨v.grid.logPoint_mono,?_,?_,?_⟩
  · intro b hB
    obtain ⟨_,_,_,hr⟩ := v.grid_regular hB e w hT hs hc hd hi
    exact hr.marked hu
  · intro b hB
    obtain ⟨_,_,_,hr⟩ := v.grid_regular hB e w hT hs hc hd hi
    exact ⟨_,hr.safe u (Ioo_subset_Icc_self hu)⟩
  intro b hB
  have hb : β ≤ 1 := by linarith only [q.short]
  have hm := w.small.trans hs
  have hu' := segment_mem hi (Ioo_subset_Icc_self hu)
  exact ⟨_,(v.gap_at_right hB
    (e.safe w hb hT (lt_add_one T) (_,_) ⟨hu',Ioo_subset_Icc_self (hd _ hu')⟩).toInside
    ((e.matrix_close hu').trans hm) ((at_node e hi).trans hm)).origin⟩

theorem table_derivatives (v : Gauge W φ m B (scale j))
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ L : ℝ≥0, LipschitzWith L c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T)) (hi : i < k) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → ∀ b ≤ v.grid.k, ∀ᵐ x ∂(Seed.product P : Measure (ℕ → Ω)),
      HasDerivAt (fun u => Meter.reaction ((v.physicalTable p z c k i u).d b)
        (v.grid.t b) (anchor p z k i) x) ((v.physicalTable p z c k i r).P b x) r := by
  have hs' (b : ℕ) : ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → b ≤ v.grid.k →
      ∀ᵐ x ∂(Seed.product P : Measure (ℕ → Ω)),
        HasDerivAt (fun u => Meter.reaction ((v.physicalTable p z c k i u).d b)
          (v.grid.t b) (anchor p z k i) x) ((v.physicalTable p z c k i r).P b x) r := by
    by_cases hB : b ≤ v.grid.k
    · obtain ⟨_,_,_,hr⟩ := v.grid_regular hB e w hT hs hc hd hi
      filter_upwards [hr.derivative (μ := (Seed.product P : Measure (ℕ → Ω)))] with r h₀
      exact fun hu _ => h₀ hu
    exact ae_of_all _ fun _ _ h => (hB h).elim
  filter_upwards [ae_all_iff.mpr hs'] with r h₀ hr b hb
  exact h₀ b hr hb

end Gauge
end Critical.Shield.Method.Vary

