import PaperAlignment.VaryEndpointRouteGate
import Critical.TransitArcTrace

/-! A trace on a full strip only uses the two running states. The launch
clause of the auxiliary trace, which concerns identity matrices, is unused. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart.Walk
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body
open Trajectory (Rules Chart)
open Trajectory.Chart Trajectory.Body.Link LinearFlow Gauge Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R T D κ γ : ℝ} {k j : ℕ} {r : Rules} {p : Walk W m B f b k}
  {q : Plan γ} {e : Method q.setup} {F : ℝ → State → Fast} {x : ℝ}

theorem Control.route_span (h : p.Control J A H r)
    (hj : k ≤ j) (hl : j+1 < f.i.last) (hz : (p.plan A).Safe x)
    (hnar : Narrow d.s.β H (Critical.scale j) r)
    {E : ℝ} (ht : Span W φ m B J b.B r (Critical.scale j) F E) :
    Recorded W φ m B J b.B (Critical.scale j) (p.routeState x j) ∧
    Recorded W φ m B J b.B (Critical.scale (j+1)) (p.routeState x (j+1)) ∧
    dist (F (Critical.scale j) (p.routeState x j))
      (F (Critical.scale (j+1)) (p.routeState x (j+1))) ≤ E := by
  let n := f.i.last-j
  have hn : n < f.i.last+1-k := by unfold n;omega
  have hh : f.i.last-(j+1)+1 = n := by unfold n;omega
  have hlo : f.i.stopLength (n+1) = Critical.scale j := dyadic_index (by omega)
  have hhi : f.i.stopLength n = Critical.scale (j+1) := by rw [← hh,dyadic_index hl]
  have hs := h.stem hn.le hz.1 (fun i hi => hz.2 i (hi.trans hn.le))
  rw [← hlo] at hnar
  have hg := h.route_gates hn hs hnar
  have h₁ : Critical.scale j/2 ≤ f.i.stopLength (n+1) := by rw [hlo]; linarith only [scale_pos j]
  have h₂ : f.i.stopLength (n+1) ≤ f.i.stopLength n := by
    rw [hlo,hhi]; exact scale_mono (Nat.le_succ j)
  have h₃ : f.i.stopLength n ≤ 2*f.i.stopLength (n+1) := by rw [hlo,hhi,scale_succ,mul_comm]
  have h₄ : f.i.stopLength n ≤ 4*Critical.scale j := by rw [hhi,scale_succ]; linarith only [scale_pos j]
  have hh' := ht.ends h₁ h₂ h₃ h₄ (h.follows n hn) hg
  rw [← p.next hn,hhi,hlo] at hh'
  unfold routeState
  rw [hh]
  exact ⟨hh'.2.1,hh'.1,hh'.2.2⟩

theorem Control.route_direct (h : p.Control J A H r)
    (hj : k ≤ j) (hl : j+1 < f.i.last) (hx : (p.plan A).Safe x)
    (hn : Narrow d.s.β H (Critical.scale j) r)
    (ht : Batch.Trace W φ m e B J b.B R T D r j κ F)
    {z : ℕ → Record.Box}
    (h₁ : (z j).point j 2 (by norm_num) = p.routePoint x j)
    (h₂ : (z (j+1)).point (j+1) 2 (by norm_num) = p.routePoint x (j+1))
    (he : RegularEdge d.s.β D j z) : DirectMeter W φ e B R T (24*κ) j z := by
  obtain ⟨hu,hv,hd⟩ := h.route_span hj hl hx hn ht.travel
  have hm := state_inverse _ (h.route_land hj (Nat.lt_of_succ_lt hl) hx).2.toInside h₁
  have hm' := state_inverse _ (h.route_land (Nat.le_succ_of_le hj) hl hx).2.toInside h₂
  rw [← hm] at hu hd
  rw [← hm'] at hv hd
  intro g g' a a' ha ha'
  have ha₁ := ht.lower g (z j) he.1 hu _ ha
  have ha₂ := ht.upper g' (z (j+1)) he.2 hv _ ha'
  have ha₃ := (dist_triangle _ _ _).trans (add_le_add ha₁ hd)
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ _).trans ((add_le_add ha₃ ha₂).trans
    (by unfold Batch.allowance;linarith only [Real.exp_pos (-(8*(24*κ))*Critical.scale j)]))

end Critical.Shield.Method.Vary.MatrixStart.Walk
