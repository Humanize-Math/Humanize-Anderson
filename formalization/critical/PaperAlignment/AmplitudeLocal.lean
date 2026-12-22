import PaperAlignment.AmplitudePoint
import PaperAlignment.AmplitudeBoard

/-! All physical choices in the scalar strip are made before the
finite symmetry tests. In particular these tests use the given grid. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def AmplitudeStrip (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M E : ℝ) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    let A := max N (n:ℝ)
    Nonempty (Gauge W φ m B A) ∧ ∀ s : Gauge W φ m B A,
      ∃ b₀ : Gauge.Board s w N θ M, ∀ (L c Q d : ℝ) (a₀ : State),
        w = (-L,Amplitude.state c Q d,a₀) → 0 < d → d ≤ 2 → 0 < Q →
        Amplitude.FourChecks (b₀.meanField (Tangent.Radii.count N A θ)) →
        ∃ (u : ℝ) (v : State), b₀.FourDirection C E L c Q d a₀ u v

theorem amplitude_local (G : Trajectory.DirectionTest) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R C E : ℝ)
    (hprof : m.Profiles) (hu : β ≤ 1/100000000)
    (hclip : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hC : 24 ≤ C) (hj : 0 < J) (ht : 0 < θ) (hθ : θ ≤ 1/5000) (hM : 0 < M)
    (hv : ∀ᶠ N in atTop, Tangent.Origin.Window φ J C N)
    (hs : ∀ᶠ N in atTop, Gauge.StrongSafe W φ m B J R N)
    (hcov : ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N) :
    ∀ᶠ N in atTop,
      Gauge.FlightRates W φ m B J R N C → TestedFlight G W φ m B J R N C θ M hu f len →
      AmplitudeStrip W φ m B J R N C θ M E := by
  have hc' : 1 ≤ C := by linarith only [hC]
  filter_upwards [Gauge.first_roots W φ m J hu hc' hv hs hprof,
      Gauge.slope_ready W φ m J hu hC hv hs hprof,Gauge.sight_data W φ m hj hcov,
      Gauge.Board.axis_scalar_tests W φ m J R C E hu (zero_le_one.trans hc') hclip,
      hcov,eventually_gt_atTop (0:ℝ),
      Tangent.Radii.prepared ht hM,regime (zero_le_one.trans hc') ht hθ,
      Tangent.Radii.fits ht (by linarith only [hθ]),eventually_ge_atTop (10000*Amplitude.mixedCost)]
    with N hroot hready hsight htests hcover hn hgrid h hfit hN
  intro hrate htest n hstrip w hw h₀ A
  have hL := le_max_left N (n:ℝ)
  have hsite := h₀.2
  have hf := (hsite.floor_eq hn).resolve_right (ne_of_lt h₀.1)
  have hl : -w.1 ≤ 2*N := hsite.limit (f := fun u => -u.1) (g := fun _ => 2*N)
    (by fun_prop) continuousAt_const (fun ht => ht.top.trans ht.short)
  have hdist : dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 :=
    hsite.limit (f := fun u => dist (kinetic u.2.1) (kinetic u.2.2))
      (g := fun _ => (1/(n:ℝ)^4)/2) (by fun_prop) continuousAt_const (fun ht => ht.close)
  refine ⟨hcover.grids _ hL,?_⟩
  intro s
  have hw' := hsight.rooms hsite s
  have hp := hsite.plate hcover.positive hn
  have hcap := s.active_cap hcover hn hu hf rfl hsite
  have p := hfit hL (hp.1.trans hl)
  obtain ⟨hg,hq⟩ := Gauge.Plate.coupling hp hn hL
  obtain ⟨E₀,hE,H⟩ := htest n hstrip w hw h₀ _ rfl s hf hp hl hdist hw' hcap h p hg hq
  let b₀ := Gauge.Board.create p hu hw' (hgrid p) hE
  refine ⟨b₀,?_⟩
  intro L c Q d a₀ hw₀ hd hu₀ hQ hsym
  obtain ⟨u,v,hv,hD⟩ := b₀.scalar_active h hg hq hN hc' hp hcap hroot hrate hready
    G (H (hgrid p)) hsym
  exact ⟨u,v,b₀.scalar_direction hw₀ hd hu₀ hQ (zero_le_one.trans hc') hv hD
    (htests hcover b₀ h₀ hf rfl v hD)⟩

end Critical.Shield.Method.Vary
