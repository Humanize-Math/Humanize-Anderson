import Critical.FastWaveInput
import Critical.FastDropPair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastDropGridInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

theorem grid_arc (v : Gauge W φ m B (scale j)) {b : ℕ} (hB : b < v.grid.k)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ L : ℝ≥0, LipschitzWith L c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ J M H : ℝ, Meter.Drop.Arc (v.samplesAt b p z c k i) (v.samplesAt (b+1) p z c k i)
      r (v.grid.t b) (v.grid.t (b+1)) (anchor p z k i) J M H := by
  obtain ⟨J,_,C,hj⟩ := v.grid_regular hB.le e w hT hs hc hd hi
  obtain ⟨H,_,D,hh⟩ := v.grid_regular (Nat.succ_le_of_lt hB) e w hT hs hc hd hi
  have hb : β ≤ 1 := by linarith only [q.short]
  have hu : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  have he (u : ℝ) (hu' : u ∈ Icc (0:ℝ) 1) :
      Inside (scale j) (physicalLine j p z c k i u) ∧
        ‖kinetic (physicalLine j p z c k i u)‖ ≤ β/1024 :=
    ⟨(e.safe w hb hT (lt_add_one T) (_,_) ⟨segment_mem hi hu',
      Ioo_subset_Icc_self (hd _ (segment_mem hi hu'))⟩).toInside,
      (e.matrix_close (segment_mem hi hu')).trans (w.small.trans hs)⟩
  refine ⟨J,_,H,hu.mono (fun u hu => (hj.safe u hu).origin),hu.mono
    (fun u hu => (v.gap_at_right hB (he u hu).1 (he u hu).2
      ((at_node e hi).trans (w.small.trans hs))).origin),
    hu.mono (fun u hu => (hh.safe u hu).origin),?_,?_⟩
  · filter_upwards [hu] with u hu'
    have h := v.room_end (he u hu').1 (he u hu').2
    exact (h.principal_gridPhase _).trans (h.principal_gridPhase _).symm
  intro y
  have h₁ : LipschitzOnWith ⟨C,hj.rate⟩
      (fun u => (v.samplesAt b p z c k i u).V y) (Icc (0:ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y' hy' => ?_
    rw [dist_eq_norm]
    exact (hj.compare _ hx _ hy').1 y
  have h₂ : LipschitzOnWith ⟨D,hh.rate⟩
      (fun u => (v.samplesAt (b+1) p z c k i u).V y) (Icc (0:ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y' hy' => ?_
    rw [dist_eq_norm]
    exact (hh.compare _ hx _ hy').1 y
  exact (h₂.continuousOn.continuousAt hu).sub (h₁.continuousOn.continuousAt hu)

end Gauge
end Critical.Shield.Method.Vary

