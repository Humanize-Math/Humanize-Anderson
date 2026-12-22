import PaperAlignment.VaryEndpointRoutePrice

/-! Comparison with the actual bare mass difference at the first interior vertex. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRouteApexFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem duo_apex (hL : v.L = 2) (hM : ∀ j, v.M j = d.s.absolute j s.δ)
    (hσ : v.massRate = t.σ) (hη : 0 < v.η)
    (hseg : ∀ᶠ j in atTop, v.EndSegments φ W d B s m J (4*(2*b.B)) j)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    ∀ᶠ n in atTop, let f := x n
      ∀ {k} {p : Walk W m B f b k} (h : p.Control J A (|u|+1) r) {z z' : ℝ},
      (p.plan A).Safe z → (p.plan A).Safe z' →
      ActivePoint φ W s.half.half m.half.half B (Outer.threshold φ+1) rates
        (record f.i.length_pos (f.body z)) →
      ActivePoint φ W s.half.half m.half.half B (Outer.threshold φ+1) rates
        (record f.i.length_pos (f.body z')) →
      |((h.topStamp v d z').reading (v.M f.i.last) - (h.topStamp v d z).reading (v.M f.i.last)) -
        (z'-z)/f.i.width| ≤
        scale f.i.last^(-v.η)*|(z'-z)/f.i.width| + Real.exp (-v.massRate*scale f.i.last) := by
  have hav : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) v.L, Available W φ d s m p B := by
    rw [hL]
    exact o.fixed.available s m o.ready
  have ht := scale_tendsto.comp (MatrixStart.last hw)
  have hp : 0 < v.massRate := hσ.symm ▸ t.decay
  filter_upwards [duo_price o hL hσ hw,
    top_short (m:=m) (W:=W) (b:=b) (B:=B) (J:=J) (A:=A) v d r (|u|+1) hw,
    top_exact (b:=b) (J:=J) (A:=A) (H:=|u|+1) (r:=r) v d hM o.fixed.positive o.step hav hw,
    ht.eventually o.windows, ht.eventually (eventually_ge_atTop (1:ℝ)),
    hw.safe b s.half.beta o.box,hw.width b,hw.root_box,duo_defect hw,
    top_faces o.fixed.seeds o.tilt o.box hw,
    hw.length.eventually (gate_links W φ m B o.step),
    (MatrixStart.last hw).eventually hseg,(MatrixStart.last hw).eventually
      (reading_budget s.beta (show (7:ℝ) ≤ 7 from le_rfl) hp)]
    with n hprice hshort hexact hh hN hsafe hmass hcube hdef hface hlink hseg hbud
  intro f k p h z z' hz hz' ha ha'
  obtain ⟨hl,hu⟩ := f.i.dyadic h.length
  have hs₀ : f.i.stopLength 1 ≤ scale f.i.last := by
    rw [Cutoff.stopLength]; linarith only [hu]
  obtain ⟨hn,hmesh,hf⟩ := hface _ hs₀ hl
  obtain ⟨g⟩ := hh.have_gauges _ hl
  have ha₁ := hprice h hz ha
  have ha₂ := hprice h hz' ha'
  have he₁ := hexact h (hshort h hz)
  have he₂ := hexact h (hshort h hz')
  have hs : MassSlope
      (v.physicalMean φ W d B s m (v.radialChoice d B s) f.i.last f.i f.G)
      (d.s.β*scale f.i.last) f.i.length (1/4*scale f.i.last^(-v.η)) z z' := by
    cases v with
    | mk L hL' M plan recs val rate massRate η =>
      dsimp only at hL
      subst L
      let v : Chart := ⟨2,by norm_num,M,plan,recs,val,rate,massRate,η⟩
      exact top_slope (v:=v) hh h.length hN o.box g hsafe hn hmesh hlink hf hmass hdef
        hseg hcube hη o.size hz.1 hz'.1 o.scan.2.2 ha ha'
  have hr := mul_pos s.beta (scale_pos f.i.last)
  have hline : v.ReturnLine φ W d B s m f.i.last f.i.last (h.topStamp v d z) (h.topStamp v d z')
      (v.physicalMean φ W d B s m (v.radialChoice d B s) f.i.last f.i f.G)
      f.i.length z z' 7 :=
    ⟨broaden hs hr f.i.length_pos (scale_pos _),ha₁,ha₂⟩
  have hh' := ((hline.segment he₁ he₂ hbud (Nat.le_succ f.i.last) (by norm_num) hN).reading
    hr f.i.length_pos).endmass
  rw [Cutoff.width,Real.rpow_neg f.i.length_pos.le,div_inv_eq_mul,mul_comm (z'-z)]
  linarith only [hh',Real.exp_pos (-v.massRate*scale f.i.last)]

end Walk
end Critical.Shield.Method.Vary.MatrixStart
