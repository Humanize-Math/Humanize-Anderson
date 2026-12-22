import Critical.TransitGateInterior

/-! The second mean comparison, on the actual displaced trajectory,
is automatic on every complete dyadic strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateActualReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def InteriorRead (rates : Contact.Rates) (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ x l, j ≤ l → l+1 < i.last →
    v.valid i x (l+1) →
    v.Launches φ W s.half.half m.half.half i x (l+1) B (Outer.threshold φ + 1) rates →
    p.Present f A i x l →
    let y := v.point (l+1) (v.record i x (l+1))
    v.ShortClock y →
      |v.localMean φ W d B s m l (v.record i x l) -
        v.physicalMean φ W d B s m (v.radialChoice d B s) l y.i y.G y.c| ≤
          Real.exp (-(8*(2*v.massRate))*scale l)

theorem interior_read
    (hd : d.s.β ≤ 10*s.δ)
    (hσ : 8*(2*z.σ) < min r.c (d.s.β/120))
    (hsize : ScanSize φ d.s.β rates b.B)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hA : 6*b.B ≤ A)
    (hf : MeasuredFamily W φ m u B J A b f)
    (tests : p.SignalTests u J A f)
    (hstd : p.Standard)
    (hstage : ∀ N ≥ scale k, GateStage W φ m B J b.B A (4+2*|u|) N r) :
    p.InteriorRead f A z rates u J := by
  let v := p.installed f A z J
  have hρ : 0 < 8*(2*z.σ) := by linarith only [z.decay]
  obtain ⟨hr,hβ⟩ := lt_min_iff.mp hσ
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((p.held_values f A z hs data hwindows b.pos.1 hd hβ).and
      (scale_tendsto.eventually (gate_budget_decay r s.beta hρ hr hβ)))
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j₀] with j hk hj₀
  filter_upwards [hf,tests,Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    Cutoff.length_tendsto.eventually (gate_gauges m hd hs),entry_valid b s.beta hj u,
    Seed.terminal_clock (u := u)] with i ⟨t,he,hm⟩ ht hi hg hv hclock
  intro x l hl hl' hprev hgo hp y hshort
  have hkl := hk.trans hl
  have hki : k < i.last := by omega
  have hc := (ht hi hki t he).course hi hki (p.follows i hi hki)
    (hm.begins hg hv) hclock.2 hstage
  obtain ⟨t',he',hh⟩ := hp (by omega)
  obtain rfl := Option.some.inj (he'.symm.trans he)
  obtain ⟨hvalue,hdecay⟩ := h₀ l (hj₀.trans hl)
  have heq := p.vertex_record f A z hi (Nat.le_succ_of_le hkl) hl'
    ((p.installed_next f A z hl').mp hprev).1.1
  dsimp only [y] at hshort ⊢
  rw [heq] at hshort ⊢
  have hv := p.held_interior f A z hi hkl hl' hstd hc hρ hβ hdecay hA hsize hprev hgo (hh hi hki)
  have hb := hvalue (scale_mono (Nat.le_succ l)) (by rw [scale_succ,mul_comm]) hv hshort
  exact hb.trans (div_le_self (Real.exp_pos _).le (by norm_num))

end Batch
end Critical.Shield.Method.Vary
