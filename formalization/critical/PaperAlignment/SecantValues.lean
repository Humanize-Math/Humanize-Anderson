import PaperAlignment.SecantScale
import PaperAlignment.SecantRaw
import PaperAlignment.SecantLoss

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantValuesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem stripDetSmooth (x : Fast) :
    ContDiffAt ℝ 2 (fun z : Fast => (G (0,0,z.2)).det) x := by
  have he (a b : Fin 4) : ContDiffAt ℝ 2 (fun z : Fast => G (0,0,z.2) a b) x := by
    simp only [G,Matrix.of_apply]
    exact contDiffAt_const.add
      ((ContinuousLinearMap.proj (Trajectory.Body.index a b) : Coordinates.Kinetic →L[ℝ] ℝ).contDiff.contDiffAt.comp _
        contDiffAt_snd)
  simp_rw [Matrix.det_apply',Fin.prod_univ_four]
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.mul ((((he _ _).mul (he _ _)).mul (he _ _)).mul (he _ _))


def faceRaw (v : Gauge W φ m B L) (N : ℝ) (b x : State) :=
  Meter.reading μ₀ N (radiusTime (-N/100)) (v.frozenSample L x (-N/100)) (kinetic b)

theorem face_data (v : Gauge W φ m B L) (N : ℝ) (b x : State) :
    (v.faceRaw N b x).1 = N*v.frozenVar N (facePoint L x) b ∧
    G (0,0,(v.faceRaw N b x).2) = v.frozenMatrix N (facePoint L x) b := by
  simp only [frozenMatrix,frozenVar,facePoint,neg_neg]
  exact ⟨rfl,matrix_entries b (Frozen.measured μ₀ (v.frozenSample L x (-N/100)) (-N/100) b)⟩

theorem face_normalize (v : Gauge W φ m B L) (hn : 0 < N) (b x : State) :
    v.normalizedReadout N b x = N • Meter.coordinates (v.faceRaw N b x) := by
  simp only [normalizedReadout,frozenClock,frozenMatrix,facePoint,neg_neg]
  exact (scale_reading _ _ _ _ hn).symm

theorem face_smooth (hw : PowerWindow W φ m B J R N (ε/2))
    (hβ : β ≤ 1/100000000) (he : 0 < ε) (hn : 2 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N)
    (hx : x ∈ v.ReadingDomain N J R ε b) :
    DifferentiableAt ℝ Meter.coordinates (v.faceRaw N b x) := by
  obtain ⟨_,_,hG,hv⟩ := reading_bounds hw hβ he hn hl hu hx
  obtain ⟨ha,hb⟩ := v.face_data N b x
  have hN : 0 < N := by linarith only [hn]
  have hp : 0 < (v.faceRaw N b x).1 := by
    rw [ha]
    exact mul_pos hN (lt_of_lt_of_le (by positivity) hv)
  have hc := det_control (by norm_num) (by norm_num) hG
  have hd : 0 < (G (0,0,(v.faceRaw N b x).2)).det := by
    rw [hb]
    apply Real.sqrt_pos.mp
    linarith only [abs_le.mp hc]
  have hs : ContDiffAt ℝ 2 Meter.coordinates (v.faceRaw N b x) :=
    ((contDiffAt_const.mul ((stripDetSmooth _).sqrt hd.ne')).div contDiffAt_fst hp.ne').prodMk
      contDiffAt_snd
  exact hs.differentiableAt (by norm_num)

theorem raw_terminal (v : Gauge W φ m B L) (N : ℝ) (b p z : State) (c : ℝ → ℝ)
    (k i : ℕ) (u : ℝ) :
    v.stripRaw (-N/100) N p z c k i (v.grid.firstFace (-N/100)+1) (kinetic b) u =
      v.faceRaw N b (atChord p z c (segmentAt k i u)) := by
  let g := v.stripTable (-N/100) p z c k i u
  change Meter.reading μ₀ N (g.t g.n) (g.d g.n) (kinetic b) = _
  obtain ⟨_,ht,hd⟩ := v.strip_terminal p z (-N/100) u c k i
  rw [ht,hd]
  rfl

end Gauge
end Critical.Shield.Method.Vary
