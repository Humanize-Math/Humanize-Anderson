import Critical.ClockTimeMoment
import Critical.ClockTreeCollapse

/-! The angular three-point bound holds on every observation face.
Only the four-point remainder needs to be estimated. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeFourthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical TwoLoop.Physical.Character




structure BoxEnvelope (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N C ω : ℝ)
    (rates : Contact.Rates) : Prop where
  bound : ∀ {L M : ℝ} (s : Gauge W φ m B L) (x : State),
    N ≤ L → L ≤ 2*N → M ≤ N → N ≤ 2*M → Trajectory.Body.Safe β J L x →
    ∀ (v : Visit (supply P) (fun _ : Course (Space Ω) m => True)) (r : v.Retained),
      v.p = s.sample x → ObservedRecord W φ q m 2 B J rates v.p v.j →
      -M/200 ≤ r.logRadius (r.k+1) →
      ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < -M/200 →
        ThirdSize (Trajectory.Body.G x) t (boxError r (Trajectory.Body.G x) j t)
          (thirdPrice N C ω (leftTime N L) (-M/200) t)


def BoxControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∃ C ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧ 256 ≤ C ∧ capAmount rates φ β J ≤ C/2*ω ∧
    2*(|rates.L| *(2*Real.pi)^2) ≤ C ∧
    ∀ᶠ N in atTop, BoxEnvelope W φ m B J N C ω rates


open Alarm.Mass.Force
local notation "Θ" => TwoLoop.Physical.Character.allowance

theorem BoxControl.tensor (h : BoxControl W φ m B J rates)
    (hp : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B) (d : Family m) :
    TensorControl W φ m B J rates := by
  obtain ⟨C,ω,hω,hω',hc,hcap,hk,h⟩ := h
  obtain ⟨C₀,D₀,hC,hD,hmeas⟩ := Angular.measured (scope:=fun _ => True) hp hb d
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hmeas.and
    ((tiny_margins (10000000000000*Θ*C₀)).and (tiny_margins (10000000000000*Θ*D₀))))
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  have hunit : 1 ≤ C*ω := by
    unfold capAmount at hcap
    linarith only [hcap,abs_nonneg (rates.height φ β J)]
  refine ⟨C,ω,hω,hω',hc,hcap,hk,?_⟩
  filter_upwards [h,hp.profile_uniform (scope:=fun _ => True) hb d,hlarge,
    eventually_ge_atTop X,eventually_ge_atTop (1024:ℝ)] with N hm ht hlrg hX' hn
  constructor
  intro L M s x hl hu hM hM' hx v r he hv hv' j hj t ha hb'
  have hh : v.p.i.length = L := by rw [he,s.at_length]
  have hG : matrixCube (Trajectory.Body.G x) (1/32) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hn,hl]))))
  have hs : v.p.a.ω = matrixSymbol (Trajectory.Body.G x) := by
    rw [he,← (values s.pos x hx.toInside).2.2]
    rfl
  have hn' : 1 ≤ N := by linarith only [hn]
  have he' : r.logRadius 0 ≤ leftTime N L := by
    have h₀ := s.log_first_le x hb
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),(s.sample x).r.start] at h₀
    rw [r.log_first,he,leftTime]
    exact h₀.trans (le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hn') (by norm_num)))
  obtain ⟨z,hz,hz'⟩ := Angular.coordinates _ hs (Trajectory.Body.symm x) hG
  have hlen := hl.trans_eq hh.symm
  obtain ⟨h₀,h₁,h₂⟩ := hX _ (hX'.trans hlen)
  have hy := Ioo_subset_Icc_self ha
  have h₃ := h₀ v rfl hv r z hz' j hj t hy
  refine ⟨⟨z,hz,?_⟩,hm.bound s x hl hu hM hM' hx v r he hv hv' j hj t ha hb'⟩
  intro i l
  exact (h₃ i l).trans (Angular.fits hn' hlen hlrg hC hD h₁ h₂ hω hω'
    (by linarith only [hc]) hunit ((r.before hj).trans hy.1) he'
    (ht v hlen hv r j hj t hy).1)

end Gauge
end Critical.Shield.Method.Vary
