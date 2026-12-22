import PaperAlignment.VaryCrossTwinSection
import PaperAlignment.ShapeArrayTrace
import PaperAlignment.VaryEndpointRouteTopCube

/-! Initial travel to the highest dyadic point and to the first full
dyadic endpoint, measured on the launch strip and the next strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart.Walk
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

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

theorem Control.twin_cut (h : p.Control J A H r) (hx : (p.plan A).Safe x)
    (hnar : Narrow d.s.β H (f.i.stopLength 1) r)
    {E : ℝ} (ht : Span W φ m B J b.B r (Critical.scale f.i.last) F E) :
    Recorded W φ m B J b.B f.i.length (f.body x) ∧
    Recorded W φ m B J b.B (Critical.scale f.i.last) (h.topState x) ∧
    dist (F (Critical.scale f.i.last) (h.topState x)) (F f.i.length (f.body x)) ≤ E := by
  let c := p.run.firstStrip h.last
  have hn : 0 < f.i.last+1-k := by have := h.last; omega
  have hf : r.Follows c := h.follows 0 hn
  have hs := h.top_gates hn hx hnar
  obtain ⟨hl,hu⟩ := f.i.dyadic h.length
  have hp := scale_pos f.i.last
  have hm : Critical.scale f.i.last/2 ≤ f.i.stopLength 1 := by
    rw [Cutoff.stopLength]; linarith only [hl,hp]
  have hmid : f.i.stopLength 1 ≤ f.i.length := by
    rw [Cutoff.stopLength]; linarith only [hl,hp]
  have h₂ : f.i.length ≤ 2*f.i.stopLength 1 :=
    (f.i.stop_separation h.length (Nat.zero_le _)).2
  have h₃ : f.i.length ≤ 4*Critical.scale f.i.last := by linarith only [hu,hp]
  have h₀ := (ht.ends hm hmid h₂ h₃ hf hs).1
  obtain ⟨ht₁,ht₂⟩ := p.run.cut_valid h.length h.last
  have h₁ := hs _ ht₁ _ ht₂
  have he := ht hm hmid h₂ h₃ c (f.body x) hf hs _ ht₁ _ ht₂
  rw [neg_neg] at h₁ he
  exact ⟨h₀,⟨f.i.length,⟨hl,hu.le⟩,h₁⟩,he⟩

theorem Control.twin_two (h : p.Control J A H r) (hx : (p.plan A).Safe x)
    (hk : k ≤ j) (hj : j+1 = f.i.last)
    (hnar₁ : Narrow d.s.β H (f.i.stopLength 1) r)
    (hnar : Narrow d.s.β H (Critical.scale j) r)
    {E : ℝ} (ht : Span W φ m B J b.B r (Critical.scale j) F E) :
    Recorded W φ m B J b.B f.i.length (f.body x) ∧
    Recorded W φ m B J b.B (Critical.scale j) (p.routeState x j) ∧
    dist (F (Critical.scale j) (p.routeState x j)) (F f.i.length (f.body x)) ≤ 2*E := by
  have hn₀ : 0 < f.i.last+1-k := by omega
  have hn₁ : 1 < f.i.last+1-k := by omega
  have hstop : f.i.stopLength 2 = Critical.scale j := by
    simpa only [show f.i.last-j=1 by omega] using
      (dyadic_index (show j < f.i.last by omega))
  obtain ⟨hl,hu⟩ := f.i.dyadic h.length
  rw [← hj, scale_succ] at hl hu
  have hp := scale_pos j
  have hm : Critical.scale j ≤ f.i.stopLength 1 := by
    rw [Cutoff.stopLength,← hj,scale_succ]; linarith only [hl,hp]
  have hmid : f.i.stopLength 1 ≤ f.i.length := by
    rw [Cutoff.stopLength,← hj,scale_succ]; linarith only [hl,hp]
  have h₂ : f.i.length ≤ 2*f.i.stopLength 1 :=
    (f.i.stop_separation h.length (Nat.zero_le _)).2
  have h₃ : f.i.length ≤ 4*Critical.scale j := by linarith only [hu]
  have hg₀ := h.route_gates hn₀
    (h.stem hn₀.le hx.1 (fun i hi => hx.2 i (hi.trans hn₀.le))) hnar₁
  rw [← hstop] at hnar
  have hg₁ := h.route_gates hn₁
    (h.stem hn₁.le hx.1 (fun i hi => hx.2 i (hi.trans hn₁.le))) hnar
  have h₄ : Critical.scale j/2 ≤ f.i.stopLength 1 := by linarith only [hm,hp]
  have htop := ht.ends h₄ hmid h₂ h₃ (h.follows 0 hn₀) hg₀
  have h₅ : Critical.scale j/2 ≤ f.i.stopLength 2 := by rw [hstop]; linarith only [hp]
  have h₆ : f.i.stopLength 2 ≤ f.i.stopLength 1 := by rw [hstop]; exact hm
  have h₇ := (f.i.stop_separation h.length (show 1 ≤ f.i.last by omega)).2
  have hbot := ht.ends h₅ h₆ h₇ (hmid.trans h₃) (h.follows 1 hn₁) hg₁
  rw [← p.next hn₀] at htop
  rw [← p.next hn₁,hstop] at hbot
  have he : p.routeState x j = p.state 2 x := by rw [routeState,show f.i.last-j=1 by omega]
  rw [he]
  refine ⟨htop.1,hbot.2.1,?_⟩
  rw [two_mul]
  exact (dist_triangle _ (F _ (p.state 1 x)) _).trans (add_le_add hbot.2.2 htop.2.2)

end Critical.Shield.Method.Vary.MatrixStart.Walk
