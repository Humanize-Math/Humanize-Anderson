import PaperAlignment.VaryEndpointRouteInterior

/-! A common dyadic reading across the two physical pieces at the upper face. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRouteSuffixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {N K B J : ℝ}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}


open Trajectory (Chart)
open Trajectory.Chart
variable {v : Chart} {d : LocalPlan (v.rate/2)} {s : Plan d.s.β} {m : Method s.setup}
  {j : ℕ} {z : ℝ}


variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {ν : Law}
  {t : Batch.Transit} {rates : Contact.Rates} {e : TailRange}


namespace Walk
variable {p : Walk W m B f b k} {a ρ V V' H₀ : ℝ}

theorem Control.suffix_hold (h : p.Control J A H r)
    (hj : k ≤ j) (hl : j+1 = f.i.last)
    (hs : GateSight W φ m B J b.B (f.i.stopLength 1) r ∧
        GateSight W φ m.half B J b.B (f.i.stopLength 1) r)
    (hhigh : GateSight W φ m.half B J b.B (Critical.scale f.i.last) r)
    (hlow : GateSight W φ m B J b.B (Critical.scale j) r)
    (hn₀ : Narrow d.s.β H (f.i.stopLength 1) r)
    (hn' : Narrow (d.s.β/2) H (f.i.stopLength 1) r)
    (hn₁ : Narrow d.s.β H (Critical.scale j) r)
    (hw : GateWindow W φ m.half B J b.B (Critical.scale f.i.last))
    (hv : GateReserve (d.s.β/2) (ρ/2) (Critical.scale f.i.last) V r)
    (hv' : GateReserve d.s.β ρ (Critical.scale j) V' r)
    (ha : (p.plan A).Safe a) (hρ : 0 < ρ) (hβ : ρ < d.s.β/120)
    (hg : GateStage W φ m B J b.B A H₀ (Critical.scale j) r)
    (hactive : ActivePoint φ W s.half.half m.half.half B R rates
      (record f.i.length_pos (f.body a)))
    (hcost : rates.height φ (d.s.β/2/2) R ≤ b.B/10) :
    ∀ w : Gauge W φ m B (Critical.scale j),
    Descent.HeldAt W φ m B J b.B (Critical.scale j) (Critical.scale f.i.last)
      (h.topState a) (w.mark (p.routeState a j)) ρ := by
  have he : f.i.stopLength 2 = Critical.scale j := by
    rw [Cutoff.stopLength,← hl,Nat.add_sub_cancel]
  have hn : 1 < f.i.last+1-k := by omega
  rw [← he] at hlow hn₁ hv' hg ⊢
  obtain ⟨ξ,ht,hi⟩ := h.top_target hs.2 hhigh hn₀ hn' hw hv ha (half_pos hρ) hg hn hactive hcost
  intro w
  rw [routeState,show f.i.last-j+1=2 by omega]
  exact h.top_next hs.1 hlow hv' ha hn₀ hn₁ hg hρ hβ hn w ht hi

theorem suffix_read (hL : v.L = 2)
    (o : DuoData φ W u d s m B b J A r t rates e)
    (hβ : 8*(2*v.massRate) < d.s.β/120) :
    ∀ᶠ j in atTop, ∀ {w y : Record.Box} {X : State} {l : ℕ}, j+1 = l →
    y.point l 2 (by norm_num) = record (scale_pos l) X →
    v.ShortClock (v.point l y) → v.ExactAt φ W d B s m l y →
    v.ExactAt φ W d B s m j w →
    Descent.HeldAt W φ m B J b.B (scale j) (scale l) X
      (v.localMean φ W d B s m j w) (8*(2*v.massRate)) →
    PairedRead v φ W d m B b.B j w y := by
  cases v with
  | mk L hL' M plan recs val rate massRate η =>
    dsimp only at hL
    subst L
    let v : Chart := ⟨2,by norm_num,M,plan,recs,val,rate,massRate,η⟩
    filter_upwards [apex_reading v d o.fixed.seeds o.tilt
      (o.stage.mono fun _ h => h.window) b.pos.1 o.step hβ] with j hj
    rintro w y X _ rfl he hc hhi hlo hh
    refine ⟨hc,?_,hlo,hhi,?_⟩
    · change v.ShortClock (y.point (j+1) 2 (by norm_num)) at hc
      rw [he] at hc
      dsimp only [Chart.point]
      rw [he]
      exact (hj (scale_mono (Nat.le_succ j)) (by rw [scale_succ,mul_comm]) hh hc).1
    change v.ShortClock (y.point (j+1) 2 (by norm_num)) at hc
    rw [he] at hc
    dsimp only [Chart.point]
    rw [he]
    exact (hj (scale_mono (Nat.le_succ j)) (by rw [scale_succ,mul_comm]) hh hc).2

end Walk
end Critical.Shield.Method.Vary.MatrixStart
