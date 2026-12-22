import Critical.TransitSameMode
import Critical.TransitLevelAlong
import Critical.TransitLevelControl

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitSameFastInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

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
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

def FastClose (κ : ℝ) (n : ℕ) (w y : Record.Box) : Prop :=
  Secant.weight (scale n) (firstChange n w y) (secondChange w y) ≤
    Real.exp (-(3*κ)*scale n)

def SameModes (J u κ : ℝ) : Prop :=
  let v := p.installed f A z J
  ∃ᶠ R : ℝ in atTop, ∃ᶠ T : ℝ in atTop,
    ∃ K δ L ξ : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ < 1 ∧ 0 < L ∧ 2*ξ+δ < 1/2 ∧
      Ample (K/2) ∧ L ≤ (K/2)/4 ∧ ∀ C > (0:ℝ),
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (v.plan i).Ready → ∀ x l, j ≤ l → l < i.last →
      v.valid i x (l+1) → p.Present f A i x l →
      (∀ a, a = (v.plan i).base ∨ a = x →
        v.SuffixAdj i a (l+1) r.outerCost r.δ r.c ∧ v.Propagation C r.δ i a (l+1)) →
      let w := v.record i (v.plan i).base
      let y := v.record i x
      (∀ n, l+1 ≤ n → n ≤ i.last → Ends (d.s.β/2) (max C z.D) n (w n) (y n)) →
      FastClose κ i.last (w i.last) (y i.last) ∧
        ∀ n, l+1 ≤ n → n < i.last → FourModes W φ m B R T w y n K δ κ L ξ

def FastControl (J u κ : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (v.plan i).Ready → ∀ x l, j ≤ l → l < i.last →
      v.valid i x (l+1) → p.Present f A i x l →
      FastClose κ (l+1) (v.record i (v.plan i).base (l+1)) (v.record i x (l+1))

variable {p f A z} {κ C : ℝ}

theorem SameModes.fast (h : p.SameModes f A z J u κ) (hk : 0 < κ)
    (ht : p.Travelled f A z J C u) (hC : 0 < C)
    (hg : p.CentralGuard f A z J u) (hwide : p.FullTop f A z J u)
    (hr : ∀ᶠ R in atTop, ∀ᶠ T in atTop, Gauge.FastWindow W φ m B R T) :
    p.FastControl f A z J u κ := by
  let v := p.installed f A z J
  obtain ⟨R,hR,hr'⟩ := (h.and_eventually hr).exists
  obtain ⟨T,⟨K,δ,L,ξ,hK,hδ,hδ',hL,hξ,ha,h₀,hmode⟩,hw⟩ := (hR.and_eventually hr').exists
  obtain ⟨j₀,h₁⟩ := eventually_atTop.mp
    (hw.comparisons (κ:=κ) hK hδ hδ' hL hξ ha h₀ (max C z.D))
  filter_upwards [ht,ht.along hC hg hwide,hmode C hC,eventually_ge_atTop j₀,
    Comparison.backward hK hδ hk] with j h₂ h₃ h₄ hj hback
  filter_upwards [h₂,h₃,h₄] with i h₂ h₃ h₄
  intro hi x l hl hl' hv hx
  let w := v.record i (v.plan i).base
  let y := v.record i x
  have he := h₃ x l hl hl' hv hx
  obtain ⟨htop,hm⟩ := h₄ hi x l hl hl' hv hx (h₂ x l hl hl' hv hx) he
  refine hback (l+1) i.last (Nat.le_succ_of_le hl) hl'
    (fun n => firstChange n (w n) (y n)) (fun n => secondChange (w n) (y n)) htop ?_
  intro n hn hn'
  have hb : 2*(d.s.β/2)/1000 ≤ 2*d.s.β/1000 := by linarith only [s.beta]
  have hleft := he n hn hn'.le
  have hright := he (n+1) (Nat.le_succ_of_le hn) hn'
  exact h₁ n ((hj.trans hl).trans (Nat.le_of_succ_le hn)) w y
    ⟨hleft.left.trans hb,hleft.right.trans hb,hleft.first,hleft.last⟩ hright (hm n hn hn')

end Batch
end Critical.Shield.Method.Vary
