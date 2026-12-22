import PaperAlignment.VaryEndpointRouteSuffix

/-! Uniformity at the edge incident to the first interior vertex. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRoutePenultimateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem duo_suffix (hL : v.L = 2) (hM : ∀ j, v.M j = d.s.absolute j s.δ)
    (hσ : v.massRate = t.σ)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, let f := x n
      ∀ {k} {p : Walk W m B f b k} (h : p.Control J A (|u|+1) r) {z : ℝ},
      (p.plan A).Safe z →
      ActivePoint φ W s.half.half m.half.half B (Outer.threshold φ+1) rates
        (record f.i.length_pos (f.body z)) →
      ∀ l, j ≤ l → k ≤ l → l+1=f.i.last →
      PairedRead v φ W d m B b.B l (p.routeStamp v d z l) (h.topStamp v d z) := by
  have hav : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) v.L, Available W φ d s m p B := by
    rw [hL]
    exact o.fixed.available s m o.ready
  have ht := scale_tendsto.comp (MatrixStart.last hw)
  have hp : 0 < 8*(2*v.massRate) := by rw [hσ]; have := t.decay; positivity
  have hρ : 8*(2*v.massRate) < r.c/2 := by rw [hσ]; exact (lt_min_iff.mp o.rate).1
  have hβ : 8*(2*v.massRate) < d.s.β/120 := by rw [hσ]; exact (lt_min_iff.mp o.rate).2
  have hv := gate_reserve r s.beta hp hρ hβ
  have hv' := gate_reserve r s.half.beta (half_pos hp) (by linarith only [hρ,hp])
    (by linarith only [hβ])
  have hn := narrow_eventually r s.beta (by linarith only [o.beta]) (|u|+1)
  have htend : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp ((duo_stamp o hL hM).and ((suffix_read hL o hβ).and
    ((scale_tendsto.eventually o.sight).and ((scale_tendsto.eventually hn).and
    ((scale_tendsto.eventually hv).and ((scale_tendsto.eventually o.stage).and
    ((scale_tendsto.eventually o.gauges).and ((htend.comp scale_tendsto).eventually
      (ge_mem_nhds (div_pos s.beta (by norm_num : (0:ℝ)<256)))))))))))
  filter_upwards [eventually_ge_atTop j₀] with j hj
  filter_upwards [
    top_short (m:=m) (W:=W) (b:=b) (B:=B) (J:=J) (A:=A) v d r (|u|+1) hw,
    top_exact (b:=b) (J:=J) (A:=A) (H:=|u|+1) (r:=r) v d hM o.fixed.positive o.step hav hw,
    ht.eventually o.half,ht.eventually hv',ht.eventually o.sight,
    (first_time hw).eventually o.sight,(first_time hw).eventually hn,
    (first_time hw).eventually (narrow_eventually r s.half.beta (by linarith only [o.beta]) (|u|+1))]
    with n hshort hexact hhalf ⟨V,hV⟩ hsh hs hnar hnar'
  intro f k p h z hz ha l hl hk he
  obtain ⟨hstamp,hread,hsl,hnar₁,⟨V',hV'⟩,hg,⟨w⟩,hsmall⟩ := h₀ l (hj.trans hl)
  have hheld := h.suffix_hold hk he hs hsh.2 hsl.1 hnar hnar' hnar₁ hhalf hV hV'
    hz hp hβ hg ha o.scan.2.2 w.canonical
  have ht := hshort h hz
  have he' : l < f.i.last := he ▸ Nat.lt_succ_self _
  have hx := (h.route_land hk he' hz).2
  rw [p.routeStamp_mark hL hx hsmall] at hheld
  exact hread he (h.topStamp_point v d z) ht (hexact h ht) (hstamp h hk he' hz).2 hheld

end Walk
end Critical.Shield.Method.Vary.MatrixStart
