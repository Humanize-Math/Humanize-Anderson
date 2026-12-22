import Critical.TransitTicks
import Critical.TransitSide
import Critical.TransitBalanceRates

/-! A one-point stopping estimate per step and the two mean
comparisons suffice for the entire same-cutoff mass argument. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPassageInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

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

variable {u U R T : ℝ} {e : TailRange} {rates : Contact.Rates}

def SideSteps (u J R U : ℝ) : Prop :=
  let v := p.installed f A z J
  ∃ C : ℝ, 7 ≤ C ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (v.plan i).Ready →
      ∀ b : ℝ, |b| ≤ U →
        let x := (v.plan i).base+i.width*b
        x ∈ Set.Ioo (v.plan i).I.1 (v.plan i).I.2 →
        ∀ l, j ≤ l → l < i.last →
          v.valid i x (l+1) → |v.measuredShift i b (l+1)| ≤ 2*U+1 →
          p.Cleared z J i x l ∧
          (l+1 = i.last → p.TopClock f A z J i x) ∧
          v.Side φ W d B s m R i x l ∧
          RealAxis.Resets φ (Seed.copy W 0) (v.vertex φ (Seed.copy W 0) i x l)
            (v.vertex φ (Seed.copy W 0) i x (l+1)) (scale l) C v.rate

theorem installed_base (hf : MeasuredFamily W φ m u B J A b f) :
    let v := p.installed f A z J
    ∀ᶠ i in Cutoff.approach u, (v.plan i).Ready →
      |(v.plan i).base| ≤ v.L * Real.exp (2*i.length) := by
  intro v
  filter_upwards [hf,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1),
    (v.model φ (Seed.copy W 0)).diverges.eventually (eventually_gt_atTop k),
    v.terminal_interval φ b (by change (0:ℝ) < 2; norm_num)] with i ⟨t,he,_⟩ hi hk ht
  intro hready
  have hw : (v.plan i).I = b.ends i := by
    change (p.plan f A i).I = _
    rw [p.selected f A hi hk t he]
    rfl
  apply ht
  rw [← hw]
  exact hready.1.1

variable {p f A z} [StandardBorelSpace Ω] [Nonempty Ω]

theorem SideSteps.lines (h : p.SideSteps f A z u J R U)
    (hb : 0 < B) (hU : 0 < U)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hm : ∀ v, p.Mounted v u J A f) (hp : (p.installed f A z J).SinglePath u)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J T rates e (|m.badRate|+12))
    (hj : 1 ≤ J) (hr : 0 < R) (hJ : Half.threshold φ 2 B R < J-1) (ha : 4*R < T)
    (norms : Collar.normalized m) (hη : z.η < 1/2)
    (screens : Alarm.Selection.Unbalanced.Screens W φ m 2 B (|m.badRate|+13))
    {L : ℕ} (o : Half.Readings W φ m 2 B J T z.η L)
    (hstart : ∀ᶠ i in Cutoff.approach u, (p.installed f A z J).FirstStart φ W d B s m R i) :
    p.LineSteps f A z (Half.Domain W φ m 2 B J T) u J U := by
  let v := p.installed f A z J
  obtain ⟨C,hC,hh⟩ := h
  have hgap := v.base_gap φ W d B s m hb norms u U hs data.bounds screens z.pos o
  have hlast := v.started_last φ W d B s m data le_rfl hj hr hJ ha hs u U
  have hside := v.side_chord φ W d B s m data le_rfl hj hr hJ ha hs z.decay hgap
  have hline := v.check_chord φ W d B s m hb norms u hs data.bounds screens z.pos o hη
  refine ⟨C,L+1,L,hC,?_⟩
  filter_upwards [hh,p.installed_exact f A z hb hU hm hp,
    p.installed_clock f A z hU hp,hside,hline] with j hj hv hc hs' hl
  filter_upwards [hj,hv,hc,hs',hl,hstart,hlast,p.installed_box f A z hf,
    p.installed_base f A z hf] with i hi he hclock hch hu h₀ h₁ hbox hbase
  intro hready a ha' x hx l hlow hhigh hval hshift
  obtain ⟨hclear,ht,hp',hreset⟩ := hi hready a ha' hx l hlow hhigh hval hshift
  have hbase' := hbase hready
  have h₂ := h₁ hbase' h₀ a ha'
  have h₃ := hclock a ha' (l+1) (Nat.le_succ_of_le hlow) hhigh ht
  have h₄ := he 0 (by rw [abs_zero]; exact hU.le)
  rw [mul_zero,add_zero] at h₄
  have h₅ := hch hbase' a ha' (hbox x hx) h₂ l hlow hhigh h₃
    (h₄ _ (Nat.le_succ_of_le hlow) hhigh) (he a ha' _ (Nat.le_succ_of_le hlow) hhigh) hshift hp'
  exact ⟨hclear,hu hbase' x h₂ l hlow hhigh h₃ h₅,hreset⟩

end Batch
end Critical.Shield.Method.Vary
