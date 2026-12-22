import Critical.ClockTimeBox
import Critical.ClockCutScan

/-! The connected fourth moment estimate holds on every single-time observation face. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeCutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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





open Alarm.Mass.Force
open WickPrefix

theorem box_control (hp : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B) (d : Family m) :
    BoxControl W φ m B J rates := by
  let C := max 256 (max (2*capAmount rates φ β J) (2*(|rates.L| *(2*Real.pi)^2)))
  have hc : 256 ≤ C := le_max_left _ _
  have hcap : capAmount rates φ β J ≤ C/2*1 := by
    have hu : 2*capAmount rates φ β J ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [hu]
  have hK : 2*(|rates.L| *(2*Real.pi)^2) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hc' : 1 ≤ C := by linarith only [hc]
  obtain ⟨C₀,D₀,hC,hD,hactual⟩ := Angular.observed_circuit (scope:=fun _ => True) hp hb d
  let A := C₀+651*q.setup.loss.K
  have hk := q.setup.loss.pos
  have hA : 0 ≤ A := by unfold A;positivity
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hactual.and
    ((tiny_margins (1000000000*A)).and (tiny_margins (1000000000*D₀))))
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  have hs := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hs.eventually (eventually_ge_atTop (2*Real.pi)))
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp ((hp.linear_small (scope:=fun _ => True) hb d).and
    (balance_clock (scope:=fun _ => True) (q:=q) (m:=m) (W:=W) (φ:=φ) (L:=2+1)
      (B:=B) q.setup.beta))
  refine ⟨C,1,zero_lt_one,le_rfl,hc,hcap,hK,?_⟩
  filter_upwards [hp.profile_uniform (scope:=fun _ => True) hb d,hlarge,
    eventually_ge_atTop X,eventually_ge_atTop Y,eventually_ge_atTop Z,
    tiny_margins 100000000000000000,eventually_ge_atTop (1024:ℝ)] with N ht hlrg hX' hY' hZ' hε hn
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
  obtain ⟨hsmall,hclock⟩ := hZ _ (hZ'.trans hlen)
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hjac : 1/2 ≤ Real.sqrt (Trajectory.Body.G x).det := by linarith only [hg]
  have hrun := h₀ v rfl hv r z hz' (hz.symm ▸ hG) (hz.symm ▸ hjac)
  rw [hz] at hrun
  have ho := hv.1.origin
  have hjump : (r.k:ℝ) ≤ q.setup.loss.K*v.p.i.length :=
    (Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans
      (v.p.r.count.trans (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))
  have hy := Ioo_subset_Icc_self ha
  have hi := r.inputs ho hj hy
  have hpos : 0 < r.profile j t := lt_of_lt_of_le (by have := v.p.i.length_pos; positivity)
    (ht v hlen hv r j hj t hy).1
  have h128 : 128 ≤ v.p.i.length := (show 128 ≤ N by linarith only [hn]).trans hlen
  have hR : TwoLoop.Quadrature.Rule (Trajectory.Body.G x) (radiusTime t) v.p.i.length⁻¹ :=
    ⟨by linarith only [hjac],hG,Trajectory.Body.symm x,Mass.pos t,inv_pos.mpr v.p.i.length_pos,
     by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) h128,
     ((hclock v rfl ho r).2 j hj t hy).1⟩
  have h₃ := (hsmall v rfl hv r j hj t ha (Trajectory.Body.cube x hx.matrix) hjac).b
  obtain ⟨h₄,h₅⟩ := twist_price (l:=leftTime N L) (u:=-M/200) (t:=t) hn'
    hlen hlrg hε zero_lt_one hc' h₃
  have hpack : FourPoint.Estimate r (Trajectory.Body.G x) j t
      (thirdPrice N C 1 (leftTime N L) (-M/200) t) := by
    intro k l
    have ht' := Real.exp_le_one_iff.mp (r.small_radii ho (hY _ (hY'.trans hlen)) hj hy).1
    have hm := hrun.bound k l hj hy
    rw [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same hy,
      FourPoint.error_eq hi ht'] at hm
    exact hm.trans ((FourPoint.envelope_mono (Angular.packet_switch (hn'.trans hlen) hjump hk.le)
      le_rfl _ _).trans (Angular.packet_fit hn' hlen hlrg hA hD h₁ h₂ zero_lt_one le_rfl hc'
      (by simpa only [mul_one] using hc') ((r.before hj).trans hy.1) he'
      (ht v hlen hv r j hj t hy).1))
  exact hpack.box hi (r.stationary ho d.moving hj hy) hs hpos hR hjac
    (by linarith only [h₄,h₅,show 0 ≤ |TwoLoop.Physical.B r j (Trajectory.Body.G x) t| *v.p.i.length⁻¹ by have := v.p.i.length_pos; positivity])

end Gauge
end Critical.Shield.Method.Vary

