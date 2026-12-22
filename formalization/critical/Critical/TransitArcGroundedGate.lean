import Critical.TransitArcLiveSpan

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcWideLineInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {F : State → Coordinates.Kinetic → Fast}

theorem gate_of_ground {V : ℝ} (g : Gauge W φ m.half B N) {x : State}
    (hs : Trajectory.Body.Safe (β/2) J N x) (hi : MeanPath.Interior (g.sample x) P R 0)
    (hv : 5*R ≤ 9/2*V) : GateState W φ m B J V (2*N) N x := by
  refine ⟨hs,?_⟩
  intro u
  rw [Gauge.margin_through]
  have hy : -β*(2*N) < -(β/2)*N := by linarith only [mul_pos q.beta g.pos]
  have he := u.through g x (R:=9/10*V) le_rfl rfl hy
  rw [u.rolling_at_base] at he
  refine he.mpr ?_
  intro n hn t ht _
  exact (hi.bound _ hn _ ht).le.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hv]) (g.sample x).i.variance_pos.le)

theorem grounded_gate {V A : ℝ} {g : Gauge W φ m.half B (scale j)}
    (hr : g.Region J R A D₀ T) (hv : 5*R ≤ 9/2*V)
    (a : Ends (β/2) D₀ j p p) {z : Fast} (h : g.grounded R T p F z) :
    ∃ c, GateState W φ m B J V (2*scale j) (scale j) (c,(state j p).2) ∧
      z = F (c,(state j p).2) 0 := by
  obtain ⟨c,hc,hi,he⟩ := h
  refine ⟨c,gate_of_ground g ?_ hi hv,he⟩
  have ha := a.safe hr.range hr.small hr.positive hr.inside
    (0,c) ⟨left_mem_Icc.mpr zero_le_one,Ioo_subset_Icc_self hc⟩
  have hp := scale_pos j
  rwa [curve_left (lt_of_lt_of_le (by positivity) (clock_range hr.small hp a.left).1)] at ha

theorem SideControl.uniform_line (h : v.SideControl R T p z F K N δ) (w : v.Region J R A D₀ T)
    (a : Ends β D₀ j p z) (hn : 2 ≤ N) (hk : 1 ≤ K)
    (hl : N ≤ scale j) (hu : scale j ≤ 2*N) (hd : 32*D₀ ≤ scale j) :
    ∃ x y : Fast, v.grounded R T p F x ∧ v.grounded R T z F y ∧
      ∀ θ, LinearFlow.Line x y 0 (firstChange j p z) (secondChange p z) K N δ θ := by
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
  intro θ
  refine GridLine.assemble u ht.1 ht.2 M c (fun t hz => ⟨(he t hz).1,(he t hz).2.1⟩) 0 ?_
  intro i hi
  have hc' := h.tests c hg (fun t hz => ⟨(he t hz).1,(he t hz).2.2⟩) i hi
    (fun _ hx => local_matrix a hp' hu hd i hx)
  exact hc'.piece (close_zero a w.range hi hp' hl)

end Gauge
end Critical.Shield.Method.Vary
