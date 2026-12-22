import PaperAlignment.VaryEndpointRouteData

/-! All the regular dyadic readings for a given physical walk, at once. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRouteInteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable (o : DuoData φ W u d s m B b J A r t rates e)
include o

theorem duo_stamp (hL : v.L = 2) (hM : ∀ j, v.M j = d.s.absolute j s.δ) :
    ∀ᶠ j in atTop, ∀ {f k} {p : Walk W m B f b k}, p.Control J A (|u|+1) r →
      k ≤ j → j < f.i.last → ∀ {z}, (p.plan A).Safe z →
      v.ShortClock (v.point j (p.routeStamp v d z j)) ∧ v.ExactAt φ W d B s m j (p.routeStamp v d z j) := by
  have hav : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) v.L, Available W φ d s m p B := by
    rw [hL]
    exact o.fixed.available s m o.ready
  filter_upwards [route_short v r (|u|+1),route_exact v d hM o.fixed.positive o.step hav] with j hs he
  intro f k p hp hk hl z hz
  have ht := hp.route_tuned hk hl hz
  rw [← p.routeStamp_point (v:=v) (d:=d)] at ht
  have hh := hs (w:=p.routeStamp v d z j) hp.clock ht
  exact ⟨hh,he p _ hh⟩

theorem duo_interior (hL : v.L = 2) (hM : ∀ j, v.M j = d.s.absolute j s.δ)
    (hσ : v.massRate = t.σ) (hα : 0 < v.rate)
    (hw₁ : FourierForm.Bounded w) (hε : 0 < ε)
    (ha : ActiveTest W φ m B rates w (ε/2)) :
    ∀ᶠ j in atTop, ∀ {f k} {p : Walk W m B f b k}, p.Control J A (|u|+1) r →
      k ≤ j → j+1 < f.i.last → ∀ {z}, (p.plan A).Safe z →
      |z| ≤ 2*Real.exp (2*f.i.length) →
      ε ≤ probeTest (f.law φ W z) MatrixProbe.diag w →
      PairedRead v φ W d m B b.B j (p.routeStamp v d z j) (p.routeStamp v d z (j+1)) := by
  obtain ⟨C,hC,hLens⟩ := o.lens
  have hσ' : 0 < v.massRate := hσ.symm ▸ t.decay
  have hp : 0 < 8*(2*v.massRate) := by positivity
  have hρ : 8*(2*v.massRate) < r.c := by
    have := (lt_min_iff.mp o.rate).1
    rw [← hσ] at this
    linarith only [this,hp]
  have hβ : 8*(2*v.massRate) < d.s.β/120 := by rw [hσ]; exact (lt_min_iff.mp o.rate).2
  have hlow := route_low hL o.fixed.seeds o.tilt (o.stage.mono fun _ h => h.window)
    b.pos.1 o.step hβ rfl
  have h₀ : |u|+1 ≤ 4+2*|u| := by linarith only [abs_nonneg u]
  have htend : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  obtain ⟨j₀,h₁⟩ := eventually_atTop.mp ((duo_stamp o hL hM).and
    ((shadow_vertex hα o.small hC hLens).and (route_active v d hα (2*(C+33*r.K)) hw₁ hε ha)))
  filter_upwards [hlow,scale_tendsto.eventually o.stage,scale_tendsto.eventually
    (gate_budget_decay r s.beta hp hρ hβ),eventually_ge_atTop j₀,
    (htend.comp scale_tendsto).eventually (ge_mem_nhds (div_pos s.beta (by norm_num : (0:ℝ)<256))),
    scale_tendsto.eventually o.gauges] with j hlo hgate hdec hj hscale ⟨g⟩
  intro f k p h hk hl z hz hm htest
  obtain ⟨hs,hnear,hadmit⟩ := h₁ (j+1) (Nat.le_succ_of_le hj)
  have hc := hs h (Nat.le_succ_of_le hk) hl hz
  have he := ((h₁ j hj).1 h hk (by omega) hz).2
  have hact := hadmit p z htest hc.1 (by
    rw [p.routeStamp_law hl]
    exact hnear p h (Nat.le_succ_of_le hk) hl z hz (f.inside hm))
  have hheld := h.route_held hk hl hz h₀ hgate hp hβ hdec hact o.scan.2.2 g.canonical
  have hx := (h.route_land hk (lt_trans (Nat.lt_succ_self j) hl) hz).2
  rw [p.routeStamp_mark hL hx hscale] at hheld
  obtain ⟨hstart,hprice⟩ := hlo p _ hc.1 hheld
  exact ⟨hc.1,hstart,he,hc.2,hprice⟩

end Walk
end Critical.Shield.Method.Vary.MatrixStart
