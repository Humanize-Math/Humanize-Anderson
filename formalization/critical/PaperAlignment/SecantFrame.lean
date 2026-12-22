import PaperAlignment.SecantAccount
import Critical.FastWaveFinish

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantFrameFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def secantDirection (N : ℝ) (p z : State) (k : ℕ) : Coordinates.Kinetic :=
  (arcSize N p z k)⁻¹ • (GridLine.part k • N • (kinetic z-kinetic p))

def arcMatrix (p z : State) (k i : ℕ) (u : ℝ) := Chord.mat p z (segmentAt k i u)

theorem secantDirection_bound (hn : 0 < N) (p z : State) (k : ℕ) :
    ‖secantDirection N p z k‖ ≤ 1 := by
  let Z := arcSize N p z k
  have hw : 0 ≤ Z := by unfold Z arcSize Secant.weight; positivity
  rcases hw.eq_or_lt with he|hw
  · have hh : arcSize N p z k = 0 := he.symm
    rw [secantDirection,hh,inv_zero,zero_smul,norm_zero]
    exact zero_le_one
  change ‖Z⁻¹ • GridLine.part k • N • (kinetic z-kinetic p)‖ ≤ 1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw.le),inv_mul_le_iff₀ hw,mul_one,
    smul_comm (GridLine.part k) N,norm_smul,Real.norm_of_nonneg hn.le]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem arcMatrix_derivative (hn : 0 < N) (hw : 0 < arcSize N p z k) (i : ℕ) (r : ℝ) :
    HasDerivAt (arcMatrix p z k i) ((arcSize N p z k/N) • secantDirection N p z k) r := by
  have he : (arcSize N p z k/N) • secantDirection N p z k = GridLine.part k • (kinetic z-kinetic p) := by
    rw [secantDirection,smul_smul,smul_smul,smul_smul]
    congr 1
    field_simp
    ring
  rw [he]
  exact ((segment_derivative k i r).smul_const _).const_add _

theorem Room.strip_frame (h : v.Room (-L,x,0)) (j : ℕ) :
    Meter.Frame (v.chartStage j x) (kinetic x) := by
  have he : h.data.G = G (0,0,kinetic x) := h.point_eq.2.2
  rw [h.chartStage_eq]
  intro l
  rw [h.kinetic_stage,matrixKinetic_eq_heat,Stay.D_wave,he]
  rfl

theorem ZeroMassTrack.strip_frame (h : v.ZeroMassTrack J R T p z c)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (j : ℕ) (y : ℝ) :
    Meter.Frame (v.stoppedSample y p z c k i j u) (arcMatrix p z k i u) := by
  have hx := (h.2 _ (segment_mem hi hu)).2.1
  exact (v.room_end hx.toInside (hx.small.trans hs)).strip_frame _

theorem ZeroMassTrack.finish (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y)
    {u : ℝ} (hr : u ∈ Ioo (0:ℝ) 1) (hn : 0 < N) (hw : 0 < arcSize N p z k)
    (hd : let g := v.stripTable y p z c k i u
        ∀ᵐ x ∂μ₀, HasDerivAt (fun r => Meter.reaction ((v.stripTable y p z c k i r).d g.n)
          (g.t g.n) (chordAnchor p z k i) x) (g.P g.n x) u)
    (ht : let g := v.stripTable y p z c k i u
        Meter.EndTests μ₀ (v.stoppedSample y p z c k i g.n) (g.t g.n)
          (arcMatrix p z k i) u (chordAnchor p z k i) (secantDirection N p z k)
          (g.P g.n) (arcSize N p z k) N D₀ ε H) :
    let g := v.stripTable y p z c k i u
    Meter.Finish μ₀ (g.d g.n) (g.t g.n) (chordAnchor p z k i) (secantDirection N p z k)
      (g.P g.n) (arcSize N p z k) N D₀ ε H := by
  intro g
  have ha := (chord_node (Chord.safe_ends hx hz v.pos) hi).trans (w.region.range.small.trans hs)
  obtain ⟨_,_,_,hc⟩ := h.stopped_regular w hx hz hs hi ho ha g.n
  refine ht.finish ?_ (hc.safe u (Ioo_subset_Icc_self hr)) (hc.marked hr)
    (arcMatrix_derivative hn hw i u) hd
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with s h₀
  exact ⟨h.strip_frame hs hi h₀ _ y,(hc.safe _ h₀).origin⟩

end Gauge
end Critical.Shield.Method.Vary
