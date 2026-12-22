import Critical.TransitArcMeasuredPaths

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcMeasuredEntryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}


variable {F : ℝ → State → Fast} {M N H V E ρ : ℝ}


variable {t : Launch W i b}

theorem recorded_entry (hi : 1 ≤ i.length) (hk : k < i.last)
    (hc : (p.run i hi hk).GateCourse t A J H r)
    (ht : MeasuredInterval W φ m B J b.B r F i.last D K δ κ)
    (hw : ∀ x ∈ Critical.Shooting.points (b.ends i), |t.F x| ≤ b.B →
      Trajectory.Body.Safe d.s.β J (scale i.last) (p.vertexState i x i.last) ∧
      ‖kinetic (p.vertexState i x i.last)‖ ≤ z.D/scale i.last ∧ p.TopClock f A z J i x)
    (hx : x ∈ Critical.Shooting.points (b.ends i)) (hx' : |t.F x| ≤ b.B) :
    let w := (p.installed f A z J).record i x i.last
    Recorded W φ m B J b.B i.length (Trajectory.Body.entry i x) ∧
    Recorded W φ m B J b.B (scale i.last) (state i.last w) ∧
    dist (F (scale i.last) (state i.last w)) (F i.length (Trajectory.Body.entry i x)) ≤
      allowance κ (scale i.last) := by
  intro w
  have ha : Arrived t (p.run i hi hk).observations A 0 {x} :=
    arrived_zero (singleton_subset_iff.mpr hx) (fun u hu => by rwa [mem_singleton_iff.mp hu])
  obtain ⟨he₀,h₁,h₂⟩ := Span.cut ht.travel hc ha le_rfl (by linarith only [scale_pos i.last])
  obtain ⟨hs,hm,_⟩ := hw _ hx hx'
  have hw : state i.last w = (p.run i hi hk).upperState hi hk x :=
    (p.installed_agree f A z (J:=J) hi hk.le le_rfl (fun h => (lt_irrefl _ h).elim)).trans
      ((p.snapshot_eq hs (fun _ => hm)).trans (p.vertex_top hi hk x))
  rw [← hw] at h₁ h₂
  exact ⟨he₀,h₁,h₂⟩

variable {p f A z}

theorem IntervalTests.initial (h : IntervalTests W φ m B J b.B r K δ κ)
    (hc : p.Courses f A J H u) (hw : p.FullTop f A z J u)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ) :
    p.InitialSweep f A z J u κ := by
  intro D hD
  let v := p.installed f A z J
  have hl : Tendsto Cutoff.last (Cutoff.approach u) atTop := (v.model φ (Seed.copy W 0)).diverges
  filter_upwards [hc,hw,hl.eventually (h D hD),hl.eventually (eventually_gt_atTop k),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    hl.eventually (LinearFlow.Line.initial hK hδ hk)]
    with i hc hw ⟨F,ht⟩ hki hi hfirst
  intro t he a ha ha' x hx hx' w y hends
  obtain ⟨ha₀,ha₁,ha₂⟩ := p.recorded_entry f A z hi hki (hc hi hki t he) ht (hw t he) ha ha'
  obtain ⟨hx₀,hx₁,hx₂⟩ := p.recorded_entry f A z hi hki (hc hi hki t he) ht (hw t he) hx hx'
  obtain ⟨u,v,hu,hv,hs⟩ := ht.lower w y hends ha₁ hx₁
  have he' := ht.entry i hi rfl x a hx₀ ha₀
  have h₁ := (dist_triangle _ _ _).trans (add_le_add hu ha₂)
  have h₂ := (dist_triangle _ _ _).trans (add_le_add hv hx₂)
  have h₃ := (dist_triangle _ _ _).trans (add_le_add h₂ he')
  have hh : Real.exp (-(8*(24*κ))*scale i.last) ≤ Real.exp (-(4*κ)*scale i.last) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hk]) (scale_pos i.last).le)
  refine hfirst (hs κ) (v:=F i.length (Trajectory.Body.entry i a)) ?_ ?_
  · rw [← dist_eq_norm]
    exact h₁.trans (by unfold allowance; linarith only [hh,Real.exp_pos (-(4*κ)*scale i.last)])
  rw [← dist_eq_norm]
  exact h₃.trans (by unfold allowance; linarith only [hh,Real.exp_pos (-(4*κ)*scale i.last)])

theorem IntervalTests.compare (h : IntervalTests W φ m B J b.B r K δ κ)
    (hc : p.Courses f A J H u) (hw : p.FullTop f A z J u)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ) :
    p.InitialSweep f A z J u κ ∧ ∃ K δ, 1 ≤ K ∧ 0 < δ ∧
      p.PairedStrips f A z J u K δ κ ∧ p.PairedStrips f A z J u K δ (24*κ) :=
  ⟨h.initial hc hw hK hδ hk,K,δ,hK,hδ,h.paired hc hK (by linarith only [hk]),
    h.paired hc hK le_rfl⟩

end Batch
end Critical.Shield.Method.Vary
