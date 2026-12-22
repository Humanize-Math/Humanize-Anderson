import PaperAlignment.TargetUnique
import PaperAlignment.CoordExtract

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetStationaryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Reset

variable {q' : Plan β} {m' : Method q'.setup} {v' : Gauge W φ m' B L}
variable [StandardBorelSpace Ω] [Nonempty Ω]



theorem stationary_coords {c d : ℝ → ℝ} {u E : ℝ} {i k n : ℕ}
    (hN : 0 < N) (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hz : ¬ 0 < arcSize N p z k)
    (hc : v.TargetTrack J R T u p z c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : ℝ,
      Inside L (Chord.atMass p z (t,y)) →
      MeanPath.Interior (v.sample (Chord.atMass p z (t,y))) P R u → y = d t) :
    v.CoordStability N b p z c k i n r E := by
  have hn : ¬ 0 < Secant.weight N (clock z-clock p) (kinetic z-kinetic p) :=
    fun h => hz (arcSize_pos (Nat.zero_lt_of_lt hi) h)
  rw [Secant.weight,not_lt] at hn
  have hy : clock z-clock p = 0 := abs_eq_zero.mp
    (le_antisymm (by linarith only [hn,mul_nonneg hN.le (norm_nonneg (kinetic z-kinetic p))])
      (abs_nonneg _))
  have hg : kinetic z-kinetic p = 0 := norm_eq_zero.mp
    (le_antisymm (le_of_mul_le_mul_left
      (by rw [mul_zero]; linarith only [hn,abs_nonneg (clock z-clock p)]) hN) (norm_nonneg _))
  have he (t y : ℝ) : Chord.atMass p z (t,y) = Chord.atMass p z (0,y) := by
    simp [Chord.atMass,Chord.clockAt,Chord.mat,hy,hg]
  have hs : secantPath p z c k i =ᶠ[𝓝 r] fun _ => Chord.atMass p z (0,d 0) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    let x := GridLine.segmentAt k i t
    obtain ⟨_,hs,hm⟩ := hc.2 x (GridLine.segment_mem hi (Ioo_subset_Icc_self ht))
    rw [he x] at hs hm
    have hh := hd 0 (left_mem_Icc.mpr zero_le_one) (c x) hs.toInside hm
    change Chord.atMass p z (x,c x) = _
    rw [he x,hh]
  refine ⟨0,0,?_,?_,?_⟩
  · apply (hasDerivAt_const r (v.frozenClock N (facePoint L (Chord.atMass p z (0,d 0))) b)).congr_of_eventuallyEq
    exact hs.mono fun t ht => congrArg (fun x => v.frozenClock N (facePoint L x) b) ht
  · apply (hasDerivAt_const r (entries (v.frozenMatrix N (facePoint L (Chord.atMass p z (0,d 0))) b))).congr_of_eventuallyEq
    exact hs.mono fun t ht => congrArg (fun x => entries (v.frozenMatrix N (facePoint L x) b)) ht
  · simp [secantNorm,hy,hg]

end Gauge
end Critical.Shield.Method.Vary
