import Critical.MassInteriorLevel
import Critical.AlarmBridgeLift

noncomputable section
namespace Critical.Cap.Sweep
open Set Topology Filter
set_option maxHeartbeats 280000
variable {X : Type*} [TopologicalSpace X] {B : ℝ} {D : Set X} {F : X → ℝ}
  (p : Sweep B F D)

theorem edge_large {x : X} {s : ℝ} (hx : x ∈ D) (hB : 0 < B)
    (hs : |s| = 1) (h : 5*B < s*p.m (x,p.first)) : B < s*F x := by
  obtain ⟨v⟩ := p.radial x hx p.first p.start.1 (p.start.2 (p.stops x hx))
  have hp := p.edge_sign hx hB hs ⟨v,v.cost.trans_lt (lt_trans (by linarith only [hB]) h)⟩
  by_contra! hle
  have he : |F x| ≤ B := by
    have hh := (abs_of_pos hp).le
    rw [abs_mul,hs,one_mul] at hh
    exact hh.trans hle
  have hh := p.interior hx hB he p.first p.start.1
  have hv : |p.m (x,p.first)| < 5*B := by
    rw [m,abs_div,abs_of_pos (p.positive _ hx),div_lt_iff₀ (p.positive _ hx)]
    exact hh
  have hd := le_abs_self (s*p.m (x,p.first))
  rw [abs_mul,hs,one_mul] at hd
  exact (not_lt.mpr (hd.trans hv.le)) h

end Critical.Cap.Sweep
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmLevelLimitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link Secant.Mass
variable {A R l r κ C : ℝ} {f : ℝ × ℝ → State} {s}


theorem Ridge.large_edge (h : s.Ridge J R A) (hf : ContinuousOn f (Rect l r))
    (hs : ∀ z ∈ Rect l r, Trajectory.Body.Safe β J N (f z))
    (he : 2*(φ.radius+3) < Real.exp N)
    {z : ℝ × ℝ} {σ : ℝ} (hz : z ∈ Rect l r) (hu : |σ| = 1)
    (hd : σ * (-((f z).1-1)) = |(f z).1-1|)
    (hm : massPrice φ B R*(f z).2.1^2/(Real.exp (-N))^2 < |(f z).1-1|) :
    R < σ * s.stopped R A (f z) := by
  apply (h.sweep hf hs).edge_large hz h.positive hu
  have h0 : s.faces.index (s.faces.r 0) = 0 := by
    simpa only [Nat.cast_zero,add_zero] using s.faces.index_eq (Nat.zero_le s.faces.k)
      (left_mem_Icc.mpr (s.faces.ordered (Nat.zero_le _)))
  change 5*R < σ * (heightAt (s.sample (f z)) P (s.faces.index (s.faces.r 0))
    (s.faces.time (s.faces.r 0)) / (s.sample (f z)).i.variance)
  rw [h0,s.faces.time_first]
  exact s.signed_entry h.positive (hs _ hz) he hu hd hm

theorem Ridge.level (h : s.Ridge J R A) (hf : ContinuousOn f (Rect l r))
    (hs : ∀ z ∈ Rect l r, Trajectory.Body.Safe β J N (f z))
    (d : s.Motion f l r R κ C) (ho : l ≤ r)
    (hu : |u| < R)
    (hl : ∀ t ∈ Icc 0 1, R < 1 * s.stopped R A (f (t,l)))
    (hr : ∀ t ∈ Icc 0 1, R < -1 * s.stopped R A (f (t,r))) :
    ∃ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) ∧ ∀ t ∈ Icc (0:ℝ) 1,
      c t ∈ Ioo l r ∧ Interior (s.sample (f (t,c t))) P R u ∧
        s.stopped R A (f (t,c t)) = u ∧
        ∀ y ∈ Icc l r, s.stopped R A (f (t,y)) = u → y = c t := by
  obtain ⟨c,hc,he⟩ := (h.estimate hf hs d).level_graph hu ho
    (fun t ht => by linarith only [hl t ht,(abs_lt.mp hu).2])
    (fun t ht => by linarith only [hr t ht,(abs_lt.mp hu).1])
  refine ⟨c,hc,fun t ht => ?_⟩
  obtain ⟨hi,hz,hh⟩ := he t ht
  refine ⟨hi,?_,hz,hh⟩
  have hm := hs (t,c t) ⟨ht,Ioo_subset_Icc_self hi⟩
  rw [← hz]
  exact retained (s.valid hm) h.positive h.gap (h.radial _ hm)
    (show |s.stopped R A (f (t,c t))| ≤ R by rw [hz]; exact hu.le)

end Gauge
end Critical.Shield.Method.Vary
