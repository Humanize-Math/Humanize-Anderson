import Critical.TransitArcAgreement
import Critical.AlarmBridgeLevel
import Critical.AlarmBridgeSide
import Critical.FastFaces

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fixedGroundInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ : ℝ} {p z : Record.Box}
  {v : Gauge W φ m B (scale j)}

/-- The selected mass only uses the two non-mass coordinates. -/
def zeroInput (R T A : ℝ) (x : State) : State :=
  (Classical.epsilon (fun c : ℝ => c ∈ Icc (low N T) (high N T) ∧
    s.stopped R A (c,x.2) = 0), x.2)

def sensor (R T A M : ℝ) (x : State) : Fast :=
  project M (s.readings M) (s.zeroInput R T A x) 0

theorem sensor_entry (R T A M : ℝ) (i : Cutoff) (c : ℝ) :
    s.sensor R T A M (Trajectory.Body.entry i c) =
      s.sensor R T A M (Trajectory.Body.entry i 0) := rfl

theorem Transverse.zeroInput (h : v.Transverse J R A D₀ T)
    (a : Ends β D₀ j p p) {c : ℝ} (hc : c ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hz : v.stopped R A (c,(state j p).2) = 0) :
    v.zeroInput R T A (state j p) = (c,(state j p).2) := by
  obtain ⟨_,_,hd⟩ := h.2 a
  obtain ⟨b,_,h₁⟩ := h.1.level a hd (show |(0:ℝ)| < R by rw [abs_zero]; exact h.1.ridge.positive)
  have he (y : ℝ) (hy : y ∈ Icc (low (scale j) T) (high (scale j) T))
      (hs : v.stopped R A (y,(state j p).2) = 0) : y = b 0 := by
    refine (h₁ 0 (left_mem_Icc.mpr zero_le_one)).2.2.2 y hy ?_
    have hp := scale_pos j
    rw [curve_left (j:=j) (p:=p) (z:=p) (c:=y)
      (lt_of_lt_of_le (by positivity) (clock_range h.1.small hp a.left).1)]
    exact hs
  have hh : ∃ t ∈ Icc (low (scale j) T) (high (scale j) T),
      v.stopped R A (t,(state j p).2) = 0 := ⟨c,Ioo_subset_Icc_self hc,hz⟩
  have hs := Classical.epsilon_spec hh
  exact Prod.ext ((he _ hs.1 hs.2).trans (he c (Ioo_subset_Icc_self hc) hz).symm) rfl

theorem Transverse.sensor (h : v.Transverse J R A D₀ T)
    (ha : 5*R ≤ A) (he : OffNode β q.setup.g B (scale j))
    (a : Ends β D₀ j p p) (g : Gauge W φ m B (scale j)) (M : ℝ)
    {z : Fast} (hz : g.grounded R T p (project M (g.readings M)) z) :
    z = v.sensor R T A M (state j p) := by
  obtain ⟨c,hc,hi,rfl⟩ := hz
  have hh := (g.agree_course v he (c,(state j p).2)).stopped_zero hi h.1.ridge.positive ha
  rw [Gauge.sensor,h.zeroInput a hc hh,g.agree_readings v he M]

end Gauge
end Critical.Shield.Method.Vary
