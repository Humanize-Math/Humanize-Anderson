import Critical.AlarmBridgeTangents
import Critical.AlarmBridgeRegion

/-! A comparison side at a given physical cutoff. We select the
mass by a common sweep. Only derivatives along the resulting section
are used, with a new anchor at the left endpoint of each piece. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeSideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 216000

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
variable {A R l r κ C T D₀ δ θ : ℝ} {p z : Record.Box}
  {v : Gauge W φ m B (scale j)}

def grounded (v : Gauge W φ m B (scale j)) (R T : ℝ) (p : Record.Box)
    (F : State → Coordinates.Kinetic → Fast) (y : Fast) : Prop :=
  ∃ c ∈ Ioo (low (scale j) T) (high (scale j) T),
    Interior (v.sample (c,(state j p).2)) P R 0 ∧ y = F (c,(state j p).2) 0

def sectionAt (j : ℕ) (p z : Record.Box) (F : State → Coordinates.Kinetic → Fast)
    (c : ℝ → ℝ) (k i : ℕ) (t : ℝ) :=
  F (curve j p z (segmentAt k i t,c (segmentAt k i t)))

def firstChange (j : ℕ) (p z : Record.Box) := Record.Box.clock j z - Record.Box.clock j p

def secondChange (p z : Record.Box) := z.coordinates-p.coordinates

structure SideControl (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (F : State → Coordinates.Kinetic → Fast) (K N δ : ℝ) : Prop where
  terminal : ∃ κ C, v.Motion (curve j p z) (low (scale j) T) (high (scale j) T) R κ C
  tests : ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      GridLine.Tests (sectionAt j p z F c (count N) i) a
        (GridLine.part (count N) • Secant.normalize N (firstChange j p z) (secondChange p z))
        (GridLine.part (count N) * Secant.weight N (firstChange j p z) (secondChange p z)) K N δ

variable {F : State → Coordinates.Kinetic → Fast}

theorem SideControl.line (h : v.SideControl R T p z F K N δ) (w : v.Region J R A D₀ T)
    (a : Ends β D₀ j p z) (hn : 2 ≤ N) (hk : 1 ≤ K)
    (hl : N ≤ scale j) (hu : scale j ≤ 2*N) (hd : 32*D₀ ≤ scale j) (θ : ℝ) :
    ∃ x y : Fast, v.grounded R T p F x ∧ v.grounded R T z F y ∧
      Line x y 0 (firstChange j p z) (secondChange p z) K N δ θ := by
  obtain ⟨κ,C,hc⟩ := h.terminal
  obtain ⟨u,c,hg,he⟩ := w.select a hc
  let M := fun (t b : ℝ) => F (curve j p z (t,b)) 0
  have hp := scale_pos j
  have hp' : 0 < N := by linarith
  have ht := GridLine.size hn hk
  have h₀ := he 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := he 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨M 0 (c 0),M 1 (c 1),⟨c 0,h₀.1,?_⟩,⟨c 1,h₁.1,?_⟩,?_⟩
  · have hb := curve_left (j := j) (p := p) (z := z) (c := c 0)
      (lt_of_lt_of_le (by positivity) (clock_range w.small hp a.left).1)
    have hh := h₀.2.2
    rw [hb] at hh
    exact ⟨hh,congrArg (fun x => F x 0) hb⟩
  · have hb := curve_right (j := j) (z := z) (p := p) (c := c 1)
      (lt_of_lt_of_le (by positivity) (clock_range w.small hp a.right).1)
    have hh := h₁.2.2
    rw [hb] at hh
    exact ⟨hh,congrArg (fun x => F x 0) hb⟩
  refine GridLine.assemble u ht.1 ht.2 M c (fun t hz => ⟨(he t hz).1,(he t hz).2.1⟩) 0 ?_
  intro i hi
  have hc' := h.tests c hg (fun t hz => ⟨(he t hz).1,(he t hz).2.2⟩) i hi
    (fun _ hx => local_matrix a hp' hu hd i hx)
  exact hc'.piece (close_zero a w.range hi hp' hl)

end Gauge
end Critical.Shield.Method.Vary

