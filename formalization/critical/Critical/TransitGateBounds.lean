import Critical.TransitGateStart
import Critical.TransitGatePrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateBoundsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open MeanPath


variable {u U T : ℝ} {e : TailRange} {rates : Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem gate_clock (hi : 1 ≤ i.length) :
    i.stopLength 1 ≤ i.length ∧ i.length ≤ 2*i.stopLength 1 ∧
    i.stopLength 1 ≤ scale i.last := by
  obtain ⟨hl,hh⟩ := i.dyadic hi
  rw [Cutoff.stopLength]
  constructor
  · linarith only [hl,hi]
  exact ⟨by linarith only [hh],by linarith only [hh]⟩

theorem gate_limit (u : ℝ) :
    Tendsto (fun i => i.stopLength 1) (Cutoff.approach u) atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (2*t))] with i hi ht
  linarith only [ht,(gate_clock hi).2.1]

/- The factor on the first strip is uniform in the position of the
cutoff between two dyadic lengths. Only the base mass needs a cap test. -/
include z in
theorem first_readings (hU : 0 < U)
    (hb : 0 < B) (norms : Collar.normalized m)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J T rates e (|m.badRate|+12))
    (hT : 4*((3/2)*b.B) < T)
    (hj : b.M ≤ J)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i)) :
    ∀ᶠ i in Cutoff.approach u, ∀ (hn : 0 < (⌊i.length⌋₊:ℝ))
      (s₁ : Mesh s.setup (i.stopLength 1) (micro (2+1) B i)),
      let c := (p.plan f A i).base
      let F := entrance W φ m B i hn s₁
      let R := (3/2)*b.B
      (∀ j ≤ s₁.k, ∀ t ∈ s₁.arc j, |heightAt (F c) P j t| < 4*R*i.variance) →
      ∀ a : ℝ, |a| ≤ U →
      |m.terminalRead P (F c) - m.terminalRead P (F (c+i.width*a))| ≤ 1/2 := by
  let v := p.installed f A z J
  obtain ⟨D,hD⟩ := hs s
  have hw := (Cutoff.width_tendsto (u := u)).mul_const U
  rw [zero_mul] at hw
  have hw' := hw.const_mul (gateFactor s)
  rw [mul_zero] at hw'
  have hg := (Cutoff.variance_zero (u := u)).const_mul J
  rw [mul_zero] at hg
  have hd : 0 < 2*(d.s.β/2)/1000 := by have := s.beta; positivity
  have hmass := Chart.shot_mass (q := v) history hj U
  have h₀ : 0 < T := by linarith only [hT,b.pos.1]
  filter_upwards [history,b.faces (Seed.copy W 0),Trajectory.Plan.corridor b (Seed.copy W 0) U,
    v.terminal_interval φ b (by change (0:ℝ) < 2; norm_num),Chart.terminal_corridor,
    Seed.defect hd,hmass,Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    (gate_limit u).eventually (eventually_ge_atTop D),
    (gate_limit u).eventually (Shield.fits s.setup m.width.B),
    (gate_limit u).eventually (data.bounds.end_stage (by norm_num) hb norms),
    Cutoff.length_tendsto.eventually (data.compare h₀ hT),
    hw.eventually (ge_mem_nhds (Real.sqrt_pos.mpr (half_pos s.beta))),
    hw'.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hg.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 2+1))]
      with i hist hface hc hi hcorr hsmall hm hl h₁ h₂ hstage hcompare ht hprice hvar
  intro hn s₁ c F R hstart a ha
  obtain ⟨hlo,hhi,_⟩ := gate_clock hl
  have hbase := (hist.some.ready hface).1
  have hbox (w : ℝ) (hw : |w| ≤ U) : |c+i.width*w| ≤ 2*Real.exp (2*i.length) := by
    have hh := hc _ hist.some hbase w hw
    rw [hist.some.box] at hh
    exact hi _ ⟨hh.1.le,hh.2.le⟩
  have hz : |(0:ℝ)| ≤ U := by rw [abs_zero]; exact hU.le
  have hcm : |c| ≤ 2*Real.exp (2*i.length) := by simpa using hbox 0 hz
  have hc' : |c-1| < J*i.variance/i.ε^2 := by
    have h := hm 0 hz
    change |c + i.width*0-1| < _ at h
    simpa using h
  let p' := v.terminalPoint i c hcorr hcm
  have he : p'.i.y*Real.sqrt p'.G.det/p'.i.length-1 = i.y/i.length-1 := by
    simp only [p',Chart.terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one]
  have hG := matrixCube_of_upper p'.symm p'.cube
  have hcub {w : ℝ} (hw : 0 ≤ w) : matrixCube p'.G w := by
    intro l k
    change |(1 : KineticMatrix) l k - (1:KineticMatrix) l k| ≤ w
    rwa [sub_self,abs_zero]
  have htrue : Seed.Principal p'.kinetic := Seed.free_principal
  have hst := (hD _ h₁ i hlo hhi hcorr.strength).1
  have hfit := h₂ i hlo
  have hclose : |c+i.width*a-c| ≤ i.width*U := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos i.width_pos]
    exact mul_le_mul_of_nonneg_left ha i.width_pos.le
  have htop : |p'.i.y*Real.sqrt p'.G.det/p'.i.length-1| ≤ 2*(d.s.β/2)/1000 := by rwa [he]
  have hnear : matrixCube p'.G (1/Real.sqrt p'.i.length) := hcub (by positivity)
  have hcapped : Trajectory.Chart.RunsIn W φ (BeforeCap (m := m) P (4*R))
      (2+1) B (i.stopLength 1) i c (i.y/i.length-1) hG :=
    fun _ _ => Half.all_before (r₁ := s₁) (hn := hn) hstart
  have hprobe (w : ℝ) (hw : |w| ≤ U) :
      Trajectory.Chart.RunsIn W φ (Half.Domain W φ m 2 B J T)
        (2+1) B (i.stopLength 1) i (c+i.width*w) (i.y/i.length-1) hG := by
    intro hn' s'
    let z' := Vary.atMass p' (c+i.width*w) (hbox w hw)
    have hclose : |c-(c+i.width*w)| ≤ Real.sqrt (d.s.β/2) := by
      rw [abs_sub_comm,add_sub_cancel_left,abs_mul,abs_of_pos i.width_pos]
      exact (mul_le_mul_of_nonneg_left hw i.width_pos.le).trans ht
    have h₀ := hcompare p' s' hst hfit htrue htop hnear hc'
    unfold Tilt.course at h₀
    rw [he] at h₀
    have hh := (h₀ (hcapped hn' s') _ (hbox w hw) hclose (hm w hw)).1
    refine ⟨hh,i.length,i.stopLength 1,z',s',hst,hfit,htrue,hm w hw,htop,hnear,?_⟩
    change _ = Alarm.physical W φ m (2+1) B _ i _ (p'.i.y*Real.sqrt p'.G.det/p'.i.length-1)
      hG _ _
    rw [he]
    rfl
  obtain ⟨_,_,_,_,_,_,hready,hread⟩ := hstage (i := i) (x := i.y/i.length-1) hG hn s₁
    hlo hhi (hcub (by have := s.setup.pos; positivity)) htrue
    (hsmall.trans (by linarith only [s.beta]))
  have hread' (w : ℝ) (hw : |w| ≤ U) :=
    hread (c+i.width*w) ((hm w hw).le.trans (div_le_div_of_nonneg_right hvar (sq_nonneg _)))
      (hprobe w hw)
  have hread₀ := hread' 0 hz
  rw [mul_zero,add_zero] at hread₀
  exact (hready.reading_lip hread₀ (hread' a ha)).trans
    ((mul_le_mul_of_nonneg_left hclose (by unfold gateFactor; have := s.setup.loss.pos; positivity)).trans hprice)

end Batch
end Critical.Shield.Method.Vary

