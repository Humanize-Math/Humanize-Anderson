import PaperAlignment.SecantBare
import PaperAlignment.SecantDerivative

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantAccountFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


def arcSize (N : ℝ) (p z : State) (k : ℕ) :=
  Secant.weight N (GridLine.part k*(clock z-clock p)) (GridLine.part k • (kinetic z-kinetic p))

/-- The two remaining moment estimates are on the physical samples,
at the actual radii with the actual derivatives of the inverse. -/
def ChordCosts (v : Gauge W φ m B L) (J R T : ℝ) (p z b : State) (N K δ d ξ : ℝ) : Prop :=
  ∀ c : ℝ → ℝ, v.ZeroMassTrack J R T p z c →
    let k := count N
    ∀ i < k,
      let a := chordAnchor p z k i
      let F := Meter.chordBare N p z k i
      let Z := arcSize N p z k
      let U := Z⁻¹ • (GridLine.part k • N • (kinetic z-kinetic p))
      (∀ t ∈ Icc (0:ℝ) 1, ‖Chord.mat p z (segmentAt k i t)-a‖ ≤ (L^4)⁻¹) →
      ∀ᵐ u : ℝ, u ∈ Ioo (0:ℝ) 1 →
        let g := v.stripTable (-N/100) p z c k i u
        (∀ j ≤ g.n, ∀ᵐ x ∂μ₀, HasDerivAt
          (fun r => Meter.reaction ((v.stripTable (-N/100) p z c k i r).d j) (g.t j) a x)
          (g.P j x) u) →
        0 < Z →
        Meter.SegmentCumulants μ₀ d N Z ξ (g.t g.n) a (kinetic b) (g.d g.n) (g.P g.n) ∧
        Nonempty (Meter.Table.Checks g μ₀ a U (F u) (deriv F u) Z K N (N^(-δ)))

theorem arcSize_pos (hk : 0 < k)
    (hw : 0 < Secant.weight N (clock z-clock p) (kinetic z-kinetic p)) :
    0 < arcSize N p z k := by
  have hh : 0 < GridLine.part k := by unfold GridLine.part; positivity
  have ha : arcSize N p z k = GridLine.part k * Secant.weight N (clock z-clock p)
      (kinetic z-kinetic p) := by
    rw [arcSize,Secant.weight,Secant.weight,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hh]
    ring
  exact ha.symm ▸ mul_pos hh hw

theorem ChordCosts.jets (h : v.ChordCosts J R T p z b N K δ D₀ ξ) (w : v.ChordStrip J R A T)
    (hw : PowerWindow W φ m B J R N (ε/2))
    (hβ : β ≤ 1/100000000) (he : 0 < ε) (hn : 2 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N)
    (hs : 1/Real.sqrt L ≤ β/1024) (ho : v.Observation (-N/100))
    (hm : ‖kinetic b‖ ≤ β/1024)
    (hx : p ∈ v.ReadingDomain N J R ε b) (hz : z ∈ v.ReadingDomain N J R ε b)
    (hd : 0 < Secant.weight N (clock z-clock p) (kinetic z-kinetic p)) :
    v.ChordJets J R T p z b N K δ D₀ ξ := by
  intro c hc k i hi a f y Q ha
  have hN : 0 < N := by linarith only [hn]
  have hZ := arcSize_pos (Nat.zero_lt_of_lt hi) hd
  filter_upwards [h c hc i hi ha,hc.table_derivatives w hx.1 hz.1 hs hi ho,
    hc.line_derivative w hi hw hβ he hn hl hu hs ho hm hx hz] with u hu ht hf hr
  let g := v.stripTable (-N/100) p z c k i u
  have hv := hc.table_valid w hx.1 hz.1 hs hi ho hr
  obtain ⟨h₁,⟨h₂⟩⟩ := hu hr (fun j _ => ht hr j) hZ
  obtain ⟨X,Y,hX,hY⟩ := h₁.translated (hc.strip_segment w hx.1 hz.1 hs hi ho hm hr g.n)
    (hv.marked g.n le_rfl)
  refine ⟨g,X,Y,_,_,_,(hf hr).deriv,hv,hX,hY,fun _ => ⟨h₂⟩,?_⟩
  intro _
  have hb := Meter.chordBare_response hN h₂.control.positive (Chord.safe_ends hx.1 hz.1 v.pos)
    w.region.range w.region.small hi hr h₂.input.measured
  rw [hb]
  change (GridLine.part k*(clock z-clock p),GridLine.part k • N • (kinetic z-kinetic p)) =
    (GridLine.part k*(clock z-clock p),N • GridLine.part k • (kinetic z-kinetic p))
  rw [smul_comm N]

end Gauge
end Critical.Shield.Method.Vary
