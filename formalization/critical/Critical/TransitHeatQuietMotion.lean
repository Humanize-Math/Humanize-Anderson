import Critical.TransitHeatQuietRaw
import Critical.TransitHeatQuietPrior
import Critical.PivotContinuation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatQuietMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall Shot.Backheat
open Trajectory (direction)
variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Every input used for this transport is an earlier full-step read, a
finite-measurement raw grid perturbation or a single-cell probability
beyond the physical cutoff. -/
def RawRead (h : s.Room w) (y : ℝ) (f n : ℕ) : Prop :=
  ∀ p : s.Shot y, ∀ {v : State} {D : ℝ}, ‖direction v‖ ≤ Real.exp (8*A) →
    p.RawList h v f n D → p.Motions h v (rawPrice v β A D)

theorem late_motion (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ (scatterPrice m+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    {b : ℝ} (hb : 0 < b) (hw : heatWidth W φ m B hb K ≤ m.C)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, 2 ≤ f → ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (_p : s.Shot y)
      (h : s.Room w),
      w ∈ Plate β J A → -A/100 ≤ y → y ≤ 0 → s.BeforeShot w y (2*R) →
      (∀ᶠ u in 𝓝 w, s.Room u) →
      h.LateCells (s.grid.firstFace y) (Real.exp (-β*A)) → RawRead h y f n := by
  have H := late_tiles W φ m hB d hc hT hh hδ hu hb hw hl hg q.beta
  have H' := late_activation W φ m hB d hT hh hδ hu hg
  have ht := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually (H.and H')
  filter_upwards [ht] with R ⟨h₁,h₂⟩
  filter_upwards [h₁,h₂] with J h₁ h₂
  obtain ⟨n,hn,h₁⟩ := h₁
  refine ⟨n,hn,?_⟩
  intro f hf
  filter_upwards [h₁ f hf,h₂,raw_tests W φ m B] with A he hi hr
  intro s w y p h hP hx hy hs hW hlate p' v D hv hd
  have ha := hi s p h hP hs hW hlate
  exact hr p' h (by linarith only [s.pos,hx]) hP.1 hW (he s p h hP hx hy hs hW ha) hv hd

def RawTailMean (s : Gauge W φ m B A) (w : Input) (v : State)
    (N R D : ℝ) (f n : ℕ) : Prop :=
  ∀ L ∈ Icc A (2*N), ∀ z : s.Shot (-β*L), s.BeforeShot w (-β*L) (2*R) →
    ∀ h : s.Room w, h.Exclusion (s.grid.firstFace (-β*L)) (crudePrice m) →
      h.LateCells (s.grid.firstFace (-β*L)) (Real.exp (-β*A)) ∧ z.RawList h v f n D

def RawTailHeat (s : Gauge W φ m B A) (w : Input) (v : State)
    (N R D : ℝ) (f n : ℕ) : Prop :=
  ∀ z : s.Shot (-N/100), s.BeforeShot w (-N/100) (2*R) →
    ∀ h : s.Room w, h.Exclusion (s.grid.firstFace (-N/100)) (crudePrice m) →
      z.RawList h v f n D

end Gauge
end Critical.Shield.Method.Vary
