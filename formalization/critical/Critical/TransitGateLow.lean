import Critical.TransitGateCentral

/-! A continuation test using only the stopped reading at the current
endpoint. At the top the same test controls both partial intervals. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateLowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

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




variable {rates : Contact.Rates} {u : ℝ}


variable {e : TailRange}

variable {H ρ : ℝ} {t : Launch W i b}
open Critical.Shooting


def Low (A R : ℝ) (i : Cutoff) (x : ℝ) (j : ℕ) : Prop :=
  ∀ hi : 1 ≤ i.length, ∀ hj : k ≤ j, ∀ hl : j < i.last,
    let g := p.run i hi (hj.trans_lt hl)
    let n := i.last-j
    |(g.gauge n (by unfold n;omega)).stopped R A (g.body (n+1) x)| ≤ 21/50*R

theorem low_strip {V V' : ℝ} (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last)
    (hA : 6*b.B ≤ A) (ctrl : Control W φ m 2 B J b.B A k)
    (hstd : p.Standard)
    (hc : (p.run i hi (by omega)).GateCourse t A J H r)
    (hρ : 0 < ρ) (hβ : ρ < d.s.β/120)
    (hdec : Descent.DecayWindow d.s.β ρ (scale j) r)
    (hres : GateReserve d.s.β ρ (i.stopLength 2) V r)
    (hres' : GateReserve d.s.β ρ (scale i.last) V' r)
    (ho : GateSight W φ m B J b.B (i.stopLength 1) r)
    (ho' : GateSight W φ m B J b.B (i.stopLength 2) r)
    (hg : GateStage W φ m B J b.B A H (scale i.last) r)
    (hgap : 10 ≤ d.s.β*i.stopLength 2)
    (ha : Arrived t (p.run i hi (by omega)).observations A (i.last-j) {x})
    (hx : p.Low A b.B i x j) :
    let v := p.installed f A z J
    Descent.HeldAt W φ m B J b.B (scale j) (scale (j+1)) (p.vertexState i x (j+1))
      (v.localMean φ W d B s m j (v.record i x j)) ρ ∧
    (j+1 = i.last → ∀ w : Gauge W φ m B (scale i.last),
      Descent.HeldAt W φ m B J b.B (scale i.last) i.length (Trajectory.Body.entry i x)
        (w.mark ((p.run i hi (by omega)).upperState hi (by omega) x)) ρ) := by
  intro v
  have hk : k < i.last := hj.trans_lt hl
  let g := p.run i hi hk
  have ridge {N : ℝ} (w : Gauge W φ m B N) (hN : scale k ≤ N) : w.Ridge J b.B A :=
    ⟨b.pos.1,by linarith only [hA,b.pos.1],fun _ hx =>
      ctrl _ (hN.trans_eq (w.at_length _).symm) (w.valid hx)⟩
  have hu := hx hi hj hl
  dsimp only at hu
  rcases Nat.eq_or_lt_of_le hl with h|h
  · have hn : 1 < i.last+1-k := by omega
    rw [show i.last-j=1 by omega] at ha
    have hu' : |(g.gauge 1 hn).stopped b.B A (g.body 2 x)| ≤ 21/50*b.B := by
      have aux {n : ℕ} (hn' : n < i.last+1-k) (he : n = 1) :
          |(g.gauge n hn').stopped b.B A (g.body (n+1) x)| ≤ 21/50*b.B →
          |(g.gauge 1 hn).stopped b.B A (g.body 2 x)| ≤ 21/50*b.B := by
        subst n
        exact id
      exact aux (n:=i.last-j) (by omega) (by omega) hu
    have hr := ridge (g.gauge _ hn) (i.stop_lower hi hk hn)
    have h₀ := hc.second_lower ho ho' hres ha hρ hβ hn hr hu'
    change j+1 = i.last at h
    constructor
    · rw [h]
      exact p.held_next f A z hi hj h hstd hc hn ha h₀
    intro _ w
    exact hc.first_lower ho ho' hres' hres ha hρ hβ hg hgap hA hn hr hu' w
      (ridge w (scale_mono hk.le))
  let n := i.last-j
  have hn : n < i.last+1-k := by unfold n;omega
  have hd : Descent.DecayWindow d.s.β ρ (i.stopLength (n+1)) r := by
    rw [show i.stopLength (n+1) = scale j from dyadic_index hl]
    exact hdec
  have h₀ := hc.from_lower hn hρ hβ hd ha (ridge (g.gauge _ hn) (i.stop_lower hi hk hn)) hu
  exact ⟨p.held_complete f A z hi hj h hstd hc ha h₀,fun he => (h.ne he).elim⟩

end Batch
end Critical.Shield.Method.Vary
