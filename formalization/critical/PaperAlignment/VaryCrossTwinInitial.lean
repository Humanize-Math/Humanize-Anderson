import PaperAlignment.VaryCrossTwinEntry

/-! Simultaneous initial estimates at the first two dyadic samples. The
first is an actual point of the launch strip, the second is a true
endpoint of the succeeding strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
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
open Trajectory.Chart Trajectory.Body.Link LinearFlow Gauge
namespace Batch
open MatrixStart
variable {B J : ℝ} {v : Chart} {d : LocalPlan (v.rate/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R T D κ γ : ℝ} {k j : ℕ} {r : Rules} {p : Walk W m B f b k}
  {F : ℝ → State → Fast} {x y : ℝ} {V K δ : ℝ}

theorem twin_narrow (r : Rules) (s : Seed.Plan d.s.β) (H : ℝ) :
    ∀ᶠ j in atTop, Narrow d.s.β H (scale j) r ∧
      ∀ i : Cutoff, 1 ≤ i.length → j ≤ i.last → Narrow d.s.β H (i.stopLength 1) r := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (narrow_eventually r s.beta (by linarith only [s.short]) H)
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop (2*T))] with j hj hj'
  refine ⟨hT _ hj,fun i hI hi => hT _ ?_⟩
  rw [Cutoff.stopLength]
  linarith only [hj',scale_mono hi,hI]

theorem TwinSection.initial (ht : TwinSection W φ m B J b.B r κ)
    (hk : 0 < κ) (H : ℝ) :
    ∀ᶠ j in atTop, ∀ {f : VaryEndpoint.Frame} {k : ℕ} {A : ℝ}
      {p : Walk W m B f b k} (h : p.Control J A H r) {x y : ℝ},
      (p.plan A).Safe x → (p.plan A).Safe y →
      (j = f.i.last → FastClose κ f.i.last (h.topStamp v d x) (h.topStamp v d y)) ∧
      (k ≤ j → j+1 = f.i.last → FastClose κ j (p.routeStamp v d x j) (p.routeStamp v d y j)) := by
  obtain ⟨K,δ,hK,hδ,hi⟩ := ht
  have hD : 0 < 8*r.accumulated := by linarith only [r.positive]
  filter_upwards [hi _ hD,twin_close W φ m B J b.B r hK hδ hk,twin_narrow r s H]
    with j ⟨F,hF,hentry⟩ hclose ⟨hnar,hfirst⟩
  intro f k A p h x y hx hy
  obtain ⟨hl,hu⟩ := f.i.dyadic h.length
  have hp := scale_pos j
  constructor
  · intro hj
    subst j
    have hn : Narrow d.s.β H (f.i.stopLength 1) r := @hfirst f.i h.length le_rfl
    have hM : f.i.length ∈ Icc (scale f.i.last/2) (4*scale f.i.last) :=
      ⟨by linarith only [hl,hp],by linarith only [hu,hp]⟩
    obtain ⟨hx₀,hx₁,hx₂⟩ := h.twin_cut hx hn hF.travel
    obtain ⟨hy₀,hy₁,hy₂⟩ := h.twin_cut hy hn hF.travel
    have hmx := state_inverse _ (h.top_balanced hx).2.toInside (h.topStamp_point v d x)
    have hmy := state_inverse _ (h.top_balanced hy).2.toInside (h.topStamp_point v d y)
    rw [← hmx] at hx₁ hx₂
    rw [← hmy] at hy₁ hy₂
    have he : 0 ≤ allowance κ (scale f.i.last) := by unfold allowance; positivity
    exact hclose hF hentry (h.top_ends hx hy hn) hM (a:=f.body x) (z:=f.body y)
      rfl hx₀ hy₀ hx₁ hy₁ (hx₂.trans (by linarith only [he])) (hy₂.trans (by linarith only [he]))
  intro hkj hj
  have hlt : j < f.i.last := by omega
  have hn : Narrow d.s.β H (f.i.stopLength 1) r := @hfirst f.i h.length hlt.le
  rw [← hj,scale_succ] at hl hu
  have hM : f.i.length ∈ Icc (scale j/2) (4*scale j) :=
    ⟨by linarith only [hl,hp],by linarith only [hu]⟩
  obtain ⟨hx₀,hx₁,hx₂⟩ := h.twin_two hx hkj hj hn hnar hF.travel
  obtain ⟨hy₀,hy₁,hy₂⟩ := h.twin_two hy hkj hj hn hnar hF.travel
  have hmx := state_inverse _ (h.route_land hkj hlt hx).2.toInside (p.routeStamp_point (v:=v) (d:=d) x j)
  have hmy := state_inverse _ (h.route_land hkj hlt hy).2.toInside (p.routeStamp_point (v:=v) (d:=d) y j)
  rw [← hmx] at hx₁ hx₂
  rw [← hmy] at hy₁ hy₂
  exact hclose hF hentry (h.route_ends hkj hlt hx hy hnar) hM (a:=f.body x) (z:=f.body y)
    rfl hx₀ hy₀ hx₁ hy₁ hx₂ hy₂

end Batch
end Critical.Shield.Method.Vary
