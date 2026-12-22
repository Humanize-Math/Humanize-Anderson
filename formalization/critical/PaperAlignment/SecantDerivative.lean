import PaperAlignment.SecantValues

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantDerivativeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem chord_measure_size {β : ℝ} (hβ : 0 < β) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ {L : ℝ}, N ≤ L →
      1/Real.sqrt L ≤ β/1024 ∧
        ∀ x b : State, ‖kinetic x‖ ≤ 1/Real.sqrt L → ‖kinetic b-kinetic x‖ ≤ N^(-ε) →
          ‖kinetic b‖ ≤ β/1024 := by
  have hh : Tendsto (fun s : ℝ => 1/Real.sqrt s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop.2 (fun x =>
      (eventually_ge_atTop (x^2)).mono (fun _ hx => Real.le_sqrt_of_sq_le hx)))
  have hp : (0:ℝ) < β/2048 := by positivity
  filter_upwards [hh.eventually (gt_mem_nhds hp),(tendsto_rpow_neg_atTop he).eventually
    (gt_mem_nhds hp),eventually_gt_atTop (0:ℝ)] with N hu ht hn
  intro L hl
  have hs : 1/Real.sqrt L < β/2048 :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt hl)) hu
  refine ⟨by linarith only [hs,hβ],?_⟩
  intro x b hx hb
  have hd : N^(-ε) < β/2048 := ht
  have hi := norm_add_le (kinetic b-kinetic x) (kinetic x)
  rw [sub_add_cancel] at hi
  linarith only [hi,hx,hb,hs,hd]

theorem ZeroMassTrack.line_derivative (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T) (hi : i < k)
    (hw : PowerWindow W φ m B J R N (ε/2))
    (hβ : β ≤ 1/100000000) (he : 0 < ε) (hn : 2 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N)
    (hs : 1/Real.sqrt L ≤ β/1024) (ho : v.Observation (-N/100))
    (hm : ‖kinetic b‖ ≤ β/1024)
    (hx : p ∈ v.ReadingDomain N J R ε b) (hz : z ∈ v.ReadingDomain N J R ε b) :
    ∀ᵐ u : ℝ, u ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (v.lineRead N b p z c k i)
        ((v.stripTable (-N/100) p z c k i u).response μ₀ N (chordAnchor p z k i) (kinetic b)) u := by
  let j := v.grid.firstFace (-N/100)+1
  let f := v.stripRaw (-N/100) N p z c k i j (kinetic b)
  have heq (u : ℝ) : f u = v.faceRaw N b (atChord p z c (segmentAt k i u)) :=
    v.raw_terminal N b p z c k i u
  have hn' : 0 < N := by linarith only [hn]
  have hh : v.lineRead N b p z c k i = fun u => N • Meter.coordinates (f u) := by
    funext u
    rw [heq]
    exact v.face_normalize hn' b _
  filter_upwards [h.strip_raw_derivative w hx.1 hz.1 hs hi ho hm N] with u hu' ht
  have hd : DifferentiableAt ℝ Meter.coordinates (f u) := by
    rw [heq]
    exact face_smooth hw hβ he hn hl hu
      (h.into hx.2.2 hz.2.2 (segment_mem hi (Ioo_subset_Icc_self ht)))
  rw [hh]
  exact (hd.hasFDerivAt.comp_hasDerivAt u (hu' ht j)).const_smul N

end Gauge
end Critical.Shield.Method.Vary
