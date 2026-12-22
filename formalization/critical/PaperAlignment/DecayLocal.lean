import PaperAlignment.DecayBoard
import Critical.TransitTestedLocal
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance localDecayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}


def DecayOnStrip (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M : ℝ)
    (r : Rules) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    let A := max N (n:ℝ)
    ∃ (s : Gauge W φ m B A) (d : Gauge.Board s w N θ M) (v : State),
      let T := s.measurements d.fit d.small d.room (d.price d.cumulant d.fourth)
      let Y := r.tests N n
      let g := w.2.1.2.1
      Shooting.Decays N A θ C g (Gauge.leading w.2.1) T v ∧
      (∀ᶠ u in 𝓝[stateBox n] w, v ∈ Y.good u) ∧
      ∀ i, w ∈ Y.use i → Trajectory.NearLip (Y.read i) w →
        Filter.limsup (fun t : ℝ => dist
          (Y.read i (Trajectory.physicalRay w (Trajectory.physicalSpeed g v) t))
          (Y.read i w) / |t|) (𝓝[≠] 0) ≤ Y.rate i

theorem local_decay (G : Trajectory.DirectionTest) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R C α : ℝ)
    (hprof : m.Profiles) (hu : β ≤ 1/100000000)
    (hclip : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (hC : 24 ≤ C) (hj : 0 < J) (ht : 0 < θ) (hθ : θ ≤ 1/5000) (hM : 0 < M)
    (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c)
    (hK : 184*(1+C)*64 ≤ K) (hδ : δ ≤ 1/400) (hr : c ≤ β/240)
    (hv : ∀ᶠ N in atTop, Tangent.Origin.Window φ J C N)
    (hs : ∀ᶠ N in atTop, Gauge.StrongSafe W φ m B J R N)
    (hcov : ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N) :
    ∀ᶠ N in atTop, Gauge.StubControl W φ m B J R N f len →
      Gauge.FlightRates W φ m B J R N C → TestedFlight G W φ m B J R N C θ M hu f len →
      DecayOnStrip W φ m B J R N C θ M ((FieldSpeed.guard W φ m B J R C θ G).limitRule (observe W φ m B J R (Gauge.wideInstrument W φ m B J R hk hd hc C α))) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (Gauge.Board.transport W φ m B)
  have hc' : 1 ≤ C := by linarith only [hC]
  filter_upwards [Gauge.first_roots W φ m J hu hc' hv hs hprof,
      Gauge.slope_ready W φ m J hu hC hv hs hprof, Gauge.end_control W φ m J R C α hu hclip hc' hα,
      Gauge.sight_data W φ m hj hcov, eventually_ge_atTop T,Gauge.Board.small_cutoff W φ m B,
      Tangent.Radii.prepared ht hM,regime (zero_le_one.trans hc') ht hθ,
      Tangent.Radii.fits ht (by linarith only [hθ]),eventually_ge_atTop C]
    with N hroot hready hend hsight hT₀ he hgrid h hfit hN
  intro hctrl hrate htest n hstrip w hw h₀ A
  have hn := hctrl.positive
  · have hL := le_max_left N (n:ℝ)
    have hsite := h₀.2
    have hf := (hsite.floor_eq hn).resolve_right (ne_of_lt h₀.1)
    have hl : -w.1 ≤ 2*N := hsite.limit (f := fun u => -u.1) (g := fun _ => 2*N)
      (by fun_prop) continuousAt_const (fun ht => ht.top.trans ht.short)
    have hdist : dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 :=
      hsite.limit (f := fun u => dist (kinetic u.2.1) (kinetic u.2.2))
        (g := fun _ => (1/(n:ℝ)^4)/2) (by fun_prop) continuousAt_const (fun ht => ht.close)
    obtain ⟨s⟩ := hctrl.base.grids _ hL
    have hw' := hsight.rooms hsite s
    have hp := hsite.plate hctrl.base.positive hn
    have hcap := s.active_cap hctrl.base hn hu hf rfl hsite
    have p := hfit hL (hp.1.trans hl)
    obtain ⟨hg,hq⟩ := Gauge.Plate.coupling hp hn hL
    obtain ⟨E,hE,H⟩ := htest n hstrip w hw h₀ _ rfl s hf hp hl hdist hw' hcap h p hg hq
    let d := Gauge.Board.create p hu hw' (hgrid p) hE
    obtain ⟨v,_,hD,hv⟩ := d.active_decay h hg hq hN hc' hk hd hc hδ hK hr hctrl (hend hctrl.base)
      h₀ hf rfl hp hcap hroot hrate hready
      (fun X hx hv => (hT _ (hT₀.trans hL) d (he d hp) X hx hv).2) G (H (hgrid p))
    refine ⟨s,d,v,hD,hv,?_⟩
    intro i hi hl
    have hh := hv.self_of_nhdsWithin hw
    exact Trajectory.physical_pointtest hg hl (hh.2 i hi)

end Critical.Shield.Method.Vary
