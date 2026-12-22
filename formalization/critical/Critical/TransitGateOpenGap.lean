import Critical.TransitGateLowRead
import Critical.TransitGateTrial

/-! Initial and interior upper mass discrepancies in the unscaled units
used by the stopped continuity test. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateOpenGapInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {U : ℝ}

def OpenGap (J u U : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (v.plan i).Ready →
    ∀ l, j ≤ l → l < i.last →
      (∀ n, l < n → n < i.last → ∀ a : ℝ, |a| ≤ U → |v.measuredShift i a n| ≤ 2*U+1) →
      ∀ a : ℝ, |a| ≤ U →
        let x := (v.plan i).base+i.width*a
        (l+1 = i.last → p.AtCut f A z J (8*(2*z.σ)) i x) →
        |v.localMean φ W d B s m (l+1) (v.record i x (l+1)) -
          v.localMean φ W d B s m (l+1) (v.record i (v.plan i).base (l+1))| ≤
          Real.sqrt (d.s.β/2)/2

private theorem close_gap {a b c d t ε : ℝ}
    (h : |a-b| ≤ t/4) (hx : |c-a| ≤ ε) (hy : |d-b| ≤ ε) (he : ε ≤ t/8) :
    |d-c| ≤ t/2 := by
  rw [abs_sub_comm]
  linarith only [h,hx,hy,he,abs_sub_le c a d,abs_sub_le a b d,abs_sub_comm b d]

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem open_gap (hB : 0 < B) (hU : 0 < U)
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hm : ∀ v, p.Mounted v u J A f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hseg : ∀ᶠ j in atTop, (p.installed f A z J).EndSegments φ W d B s m J (4*(2*b.B)) j)
    (hgate : p.GateTests f A u 1 J)
    (hcut : p.CutPrices f A z J (8*(2*z.σ)) u rates)
    (hvis : p.Visible f A z u U J) :
    p.OpenGap f A z J u U := by
  let v := p.installed f A z J
  have hr : 0 < (3/2)*b.B := by linarith only [b.pos.1]
  have hgap := v.band_start φ W d B s m u U z.pos hseg
  have hinit := v.started_last φ W d B s m data le_rfl hj hr hJ (by linarith only [b.pos.1]) hs u U
  have he := (scale_tendsto.const_mul_atTop (show 0 < 8*(2*z.σ) by linarith only [z.decay]))
  have he' := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp he)).eventually
    (ge_mem_nhds (half_pos (Real.sqrt_pos.mpr (half_pos s.beta))))
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (v.stored_gap φ W d B s m U)
  filter_upwards [hvis,p.exact_of_guard f A z hB hm,eventually_ge_atTop j₀] with j h₁ h₂ hj₀
  filter_upwards [h₁,h₂,hgap,hinit,hgate,hcut,p.installed_box f A z hf,
    p.installed_base f A z hf,history,Trajectory.Plan.corridor b (Seed.copy W 0) U,
    (v.model φ (Seed.copy W 0)).diverges.eventually he'] with
    i hv he hg hi ⟨hn,r₁,r₂,_,hsmall,_⟩ hcut hbox hbase hist hcorr hε
  intro hready l hl hl' hprev a ha x htop
  rcases Nat.eq_or_lt_of_le hl' with ht|ht
  · have hb := hbase hready
    have hx := hbox x (hcorr _ hist.some hready.1 a ha)
    have hstart : v.FirstStart φ W d B s m ((3/2)*b.B) i :=
      ⟨hn,r₂,small_of_heights hr hsmall⟩
    have hh := hg hb a ha hx (hi hb hstart a ha)
    rw [show l+1=i.last from ht]
    refine close_gap hh hcut.1 (htop ht) ?_
    change Real.exp (-(8*(2*z.σ)*scale i.last)) ≤ Real.sqrt (d.s.β/2)/2 at hε
    rw [neg_mul]
    linarith only [hε]
  have hv' := (hv l hl hl' hprev).2.1 (l+1) (Nat.le_succ _) ht.le
  have hz := hv' 0 (by rw [abs_zero];exact hU.le)
  rw [mul_zero,add_zero] at hz
  exact h₀ (l+1) (Nat.le_succ_of_le (hj₀.trans hl)) ht
    (he _ _ (Nat.le_succ_of_le hl) ht.le hz)
    (he _ _ (Nat.le_succ_of_le hl) ht.le (hv' a ha)) (hprev _ (Nat.lt_succ_self _) ht a ha)

end Batch
end Critical.Shield.Method.Vary
