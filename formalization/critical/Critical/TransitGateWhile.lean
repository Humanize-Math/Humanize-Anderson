import Critical.TransitGateOpenGap
import Critical.TransitGatePairAdjustment

/-! Continuation before the first exit uses the same mass comparison
as the return from an unbounded displacement. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateWhileInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p f A z} {U : ℝ}

theorem Adjustments.while_low (h : p.Adjustments f A z J u)
    (hu : d.s.β ≤ 1/100000000)
    (hc : p.CentralRead f A z J (8*(2*z.σ)) u)
    (hr : p.LowRead f A z J (8*(2*z.σ)) u)
    (hseg : ∀ᶠ j in atTop, (p.installed f A z J).EndSegments φ W d B s m J (4*(2*b.B)) j)
    (hgap : p.OpenGap f A z J u U)
    (hcut : p.CutPrices f A z J (8*(2*z.σ)) u rates)
    (htop : p.SoundTop f A z J u)
    (hvis : p.Visible f A z u U J)
    (hac : p.Accepted f A z u U J) :
    p.WhileLow f A z u J ((3/2)*b.B) U := by
  let v := p.installed f A z J
  have he := (scale_tendsto.const_mul_atTop (show 0 < 8*(2*z.σ) by linarith only [z.decay]))
  have he' := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp he)).eventually
    (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (hseg.and he')
  filter_upwards [h.shifted hc,hr,hgap,hvis,hac,p.clock_of_guard f A z u,
    scale_tendsto.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop j₀] with
    j h₁ h₂ h₃ h₄ h₅ h₆ hj hj₀
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆,hcut,htop U] with i hshift hread hgap hvis hac hclock hcut htop
  intro hready l hl hl' hprev hclear a ha x hlow
  have hp : p.Present f A i x l := fun _ => (hac l hl hl' hprev a ha).2
  have hv : v.valid i x (l+1) := fun n hn hn' => hclear n (Nat.le_of_succ_le hn) hn' a ha
  have hg := (hvis l hl hl' hprev).2.1 (l+1) (Nat.le_succ _) hl' a ha
  have hc' := hclock x (l+1) (Nat.le_succ_of_le hl) hl' hg (fun _ => (htop a ha).2.2)
  obtain ⟨hs,hz,hend⟩ := hread x l hl hl' hp hlow
    (fun h => hclear _ (Nat.le_succ _) h a ha) hc'
  have hm := hgap hready l hl hl' hprev a ha hend
  have hd := hshift hready x l hl hl' hv hg hp hc' hs
  obtain ⟨hseg,hε⟩ := h₀ l (hj₀.trans hl)
  have he' : Real.exp (-(8*(2*z.σ))*scale l) ≤ 1/4 := by rw [neg_mul];exact hε
  obtain ⟨hhold,hnear⟩ := hd.lower hseg (hj.trans (scale_mono hl)) z.pos hu he' hc' hm
    (hz.trans (div_le_self (Real.exp_pos _).le (by norm_num)))
  refine ⟨⟨hs,fun _ => hhold,?_⟩,hnear⟩
  intro he hi hx
  rw [he]
  have hle : Real.exp (-(8*(2*z.σ))*scale i.last)/4 ≤
      Real.exp (-(8*(2*z.σ))*scale l) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (scale_mono hl'.le) (by linarith only [z.decay])))
    linarith only [Real.exp_pos (-(8*(2*z.σ))*scale i.last)]
  exact ⟨le_trans hcut.1 hle,le_trans (hend he) hle⟩

end Batch
end Critical.Shield.Method.Vary
