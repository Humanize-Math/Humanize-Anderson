import Critical.TransitJointReach
import Critical.TransitJointDual

/-! The selected lift has a uniform rate independent of the two
bounded displacement windows. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitJointMatchedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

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

open Trajectory.Chart MeanPath

variable {rates : Contact.Rates} {u : ℝ}

variable {e : TailRange}

variable {H ρ : ℝ} {t : Launch W i b}
open Critical.Shooting

variable {R U : ℝ}


open Trajectory.Body.Link
variable {p f A z} {κ : ℝ}

theorem JointRecord.paired (h : p.JointRecord f A z J u U)
    (hU : 0 < U) (hp : (p.installed f A z J).SinglePath u)
    (ha : p.DualReach f A z J κ) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, p.Coupled f A z J u U κ (Seed.View.D s.half) (v.jointRate d)
      (v.dualAlign φ W d B s m J (4*(2*b.B))) j := by
  intro v
  obtain ⟨D,_,hD,_,he⟩ := hp.propagate hU
  have hσ : 0 < v.massRate := z.decay
  have hε := (scale_exp_tendsto (show 0 < 8*(2*v.massRate) by positivity)).eventually
    (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  have hc := hp.defect hU (show 0 < 2*(d.s.β/2)/1000 by have := s.beta; positivity)
  have hf : Tendsto Prod.fst (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_fst
  have hs : Tendsto Prod.snd (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_snd
  filter_upwards [h,he,hc,ha D hD,hε] with j hj hv hc' hfix hsmall
  have hg := ((v.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop (j+1))
  have hall := hj.and (hv.and (hc'.and hg))
  filter_upwards [hf.eventually hall,hs.eventually hall] with t
    ⟨hw,hi,hclock,hx⟩ ⟨hy,hi',hclock',hx'⟩
  intro a a' hx₀ hx₁ w y hfast
  change j+1 < t.1.last at hx
  change j+1 < t.2.last at hx'
  have hend : Ends (d.s.β/2) D (j+1) (w (j+1)) (y (j+1)) :=
    ends hD.le ((hi a hx₀).matrix_bound hD (Nat.le_succ _) hx)
      ((hi' a' hx₁).matrix_bound hD (Nat.le_succ _) hx')
      (hclock a hx₀ (j+1) (Finset.mem_Ico.mpr ⟨Nat.le_succ _,hx⟩))
      (hclock' a' hx₁ (j+1) (Finset.mem_Ico.mpr ⟨Nat.le_succ _,hx'⟩))
  obtain ⟨hw₁,hw₂,hw₃⟩ := hw a hx₀
  obtain ⟨hy₁,hy₂,hy₃⟩ := hy a' hx₁
  have hm := hfix hw₁ hw₂ hy₁ hy₂ hend hfast
  exact dual_readings hσ hsmall hm hw₃ hy₃

theorem JointRecord.product (h : p.JointRecord f A z J u U)
    (hU : 0 < U) (hp : (p.installed f A z J).SinglePath u)
    (ha : p.DualReach f A z J κ) (hκ : 0 < κ)
    (hm : p.DualModes f A z J u U κ) :
    let v := p.installed f A z J
    v.ProductModes φ W d B s m J (4*(2*b.B)) u U (v.dualAlign φ W d B s m J (4*(2*b.B))) := by
  intro v
  have hc := h.paired hU hp ha
  have hr := v.jointRate_pos d z.decay s.beta
  have hh : v.jointRate d ≤ d.s.β/1000 := min_le_right _ _
  exact hm.product hκ (zero_lt_one.trans_le (Seed.View.one s.half)) hr
    (by linarith only [hh,s.short]) hc

end Batch
end Critical.Shield.Method.Vary
