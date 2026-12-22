import PaperAlignment.VaryEndpointRoute
import Critical.TransitJointSelect
import Critical.TransitEndSegment

/-! Dyadic signed increments for two actual readings after a common lift. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRoutePairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def PairedRead (v : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (d : LocalPlan (v.rate/2)) {s : Plan d.s.β} (m : Method s.setup)
    (B R : ℝ) (j : ℕ) (w y : Record.Box) : Prop :=
  let p := v.point (j+1) y
  v.ShortClock p ∧ v.Started φ W d B s m ((3/2)*R) p j ∧
  v.ExactAt φ W d B s m j w ∧ v.ExactAt φ W d B s m (j+1) y ∧
  |v.localMean φ W d B s m j w -
      v.physicalMean φ W d B s m (v.radialChoice d B s) j p.i p.G p.c| ≤
    Real.exp (-(8*(2*v.massRate))*scale j)/4

theorem pair_increment
    (hseg : v.EndSegments φ W d B s m J (4*(2*R)) j)
    (hN : 1 ≤ scale j) (hsmall : scale j ^ (-v.η) ≤ 1/2)
    (he : Real.exp (-(8*(2*v.massRate))*scale j) ≤ 1/2)
    (hbud : ReadingBudget d.s.β 7 v.massRate j)
    {w y w' y' : Record.Box}
    (hw : PairedRead v φ W d m B R j w y) (hw' : PairedRead v φ W d m B R j w' y')
    (hc : ∃ t, v.JointChoice φ W d B s m J (4*(2*R)) j y y' t) :
    |(w'.reading (v.M j) - w.reading (v.M j)) -
      (y'.reading (v.M (j+1)) - y.reading (v.M (j+1)))| ≤
      4 * scale j ^ (-v.η) * |y'.reading (v.M (j+1)) - y.reading (v.M (j+1))| +
      4 * Real.exp (-v.massRate*scale j) := by
  obtain ⟨x,hx,_,h₁,h₂,hhi,hlo⟩ := hc
  let p := v.point (j+1) y'
  let F (k : ℕ) := v.physicalMean φ W d B s m (v.radialChoice d B s) k p.i p.G
  have hn := scale_pos j
  have hn' := scale_pos (j+1)
  have he' : Real.exp (-(8*(2*v.massRate))*scale (j+1)) ≤
      Real.exp (-(8*(2*v.massRate))*scale j)/2 := by
    rw [scale_succ,show -(8*(2*v.massRate))*(scale j*2) =
      -(8*(2*v.massRate))*scale j + -(8*(2*v.massRate))*scale j by ring,Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos (-(8*(2*v.massRate))*scale j)).le]
  have hp := Real.exp_pos (-(8*(2*v.massRate))*scale j)
  have hlo' : v.ReturnLine φ W d B s m j j w w' (F j) (scale (j+1)) x p.c 7 := by
    refine ⟨broaden (hseg j le_rfl p (scale_mono (Nat.le_succ j)) (by rw [scale_succ,mul_comm])
      x hx hw'.1 h₂) (mul_pos s.beta hn) hn' hn,?_,?_⟩
    · exact (abs_sub_le _ _ _).trans ((add_le_add hw.2.2.2.2 (hlo.trans he')).trans
        (by linarith only [hp]))
    exact hw'.2.2.2.2.trans (by linarith only [hp])
  have hhi' : v.ReturnLine φ W d B s m j (j+1) y y' (F (j+1)) (scale (j+1)) x p.c 7 := by
    refine ⟨broaden (hseg (j+1) (Nat.le_succ j) p le_rfl (by linarith only [hn'])
      x hx hw'.1 h₁) (mul_pos s.beta hn') hn' hn,?_,?_⟩
    · rw [abs_sub_comm]
      exact hhi.trans (he'.trans (by linarith only [hp]))
    change |F (j+1) p.c - F (j+1) p.c| ≤ _
    rw [sub_self,abs_zero]
    exact hp.le
  have hl := (hlo'.segment hw.2.2.1 hw'.2.2.1 hbud (Nat.le_succ j) (by norm_num) hN).reading
    (mul_pos s.beta hn) hn'
  have hu := (hhi'.segment hw.2.2.2.1 hw'.2.2.2.1 hbud le_rfl (by norm_num) hN).reading
    (mul_pos s.beta hn') hn'
  have h := Lifts.intervalM hl hu (by positivity) (by linarith only [hsmall]) (by positivity)
  linarith only [h,Real.exp_pos (-v.massRate*scale j)]

end Critical.Shield.Method.Vary.MatrixStart
