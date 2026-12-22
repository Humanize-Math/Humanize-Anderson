import Critical.AlarmBridgeTest
import Critical.RadialReading
import Critical.MassSurface
import Critical.StripSound

/-! Uniform radial controls and joint continuity on two-parameter
subsets of a fixed physical mesh. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeRideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 125000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


variable {A R l r : ℝ} {f : ℝ × ℝ → State}
abbrev Rect (l r : ℝ) := Secant.Mass.rectangle l r

theorem height_joint (hf : ContinuousOn f (Rect l r))
    (hs : ∀ z ∈ Rect l r, Trajectory.Body.Safe β J N (f z)) (hj : j ≤ s.grid.k) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => heightAt (s.sample (f p.1)) P j p.2)
      (Rect l r ×ˢ s.grid.arc j) := by
  apply real_curve_test
  intro T g hg hT
  have hc : ContinuousOn (f ∘ g) T := hf.comp hg hT
  have he (z) (hz : z ∈ T) := s.at_body (hs _ (hT hz))
  obtain ⟨h₁,h₂,h₃⟩ := moving s.pos hc (fun z hz => (hs _ (hT hz)).toInside)
  exact Along.joint (p := fun z => record s.pos (f (g z)))
    (f := fun z => s.sample (f (g z))) he h₁ h₂ h₃ hj

/-- All estimates refer to the current gauge and actual physical
records; the cap is uniform over the mass strip. -/
structure Ridge (J R A : ℝ) : Prop where
  positive : 0 < R
  gap : 4*R ≤ A
  radial : ∀ x : State, Trajectory.Body.Safe β J N x →
    RadialBound (s.sample x) P R A

theorem ridge_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Family m)
    (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ A : ℝ, ∀ᶠ N in atTop,
      ∀ s : Gauge W φ m B N, s.Ridge J R A := by
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨v,hv⟩ := (uniform_closed W φ m 2 (by norm_num) d hb hT).exists
  filter_upwards [eventually_gt_atTop (100*(radialPrice m P (rateAt v)+1)),
    eventually_gt_atTop (0:ℝ)] with R hR hp
  filter_upwards [large_height φ (rateAt v) q.beta R] with J hJ
  obtain ⟨e,h,hmean⟩ := hv J
  refine ⟨(rateAt v).height φ β J,?_⟩
  filter_upwards [radial_bound (by norm_num) hb d hh hK hk' hT h (hmean K hm)] with N hN
  exact fun g => ⟨hp,hJ,fun x hx => hN _ (g.at_length x) (g.valid hx) R hR⟩

def faces : Cap.Faces where
  k := s.grid.k
  r := s.grid.logPoint
  ordered := s.grid.logPoint_mono
  terminal := by
    rw [Mesh.logPoint,Mesh.logPoint,min_self,min_eq_right (Nat.le_succ _)]

def stopped (R A : ℝ) (x : State) := reading (s.sample x) P R A


end Gauge
end Critical.Shield.Method.Vary

