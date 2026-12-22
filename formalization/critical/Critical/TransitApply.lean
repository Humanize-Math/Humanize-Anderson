import Critical.TransitEdges

/-! Numerical continuation along real mass segments yields the
uniform-in-mass hypothesis used to pass from one strip to the next. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitApplyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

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

variable {p f A z} [StandardBorelSpace Ω] [Nonempty Ω]

theorem Edges.changes (h : p.Edges f A z u J R U)
    (hlate : p.Later f A z u U J) (htop : p.SoundTop f A z J u)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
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
    p.Changes f A z u J U := by
  let v := p.installed f A z J
  obtain ⟨_,_,hh⟩ := h
  have hgap := v.base_gap φ W d B s m hb norms u U hs data.bounds screens z.pos o
  have hlast := v.started_last φ W d B s m data le_rfl hj hr hJ ha hs u U
  have hside := v.side_chord φ W d B s m data le_rfl hj hr hJ ha hs z.decay hgap
  have hline := v.check_chord φ W d B s m hb norms u hs data.bounds screens z.pos o hη
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp
    (v.measured_change φ W d B s m (Half.Domain W φ m 2 B J T) hb norms data.bounds
      z.pos hη z.decay (L+1) L)
  filter_upwards [hh,p.installed_exact f A z hb hU hm hp,
    p.installed_clock f A z hU hp,hside,hline,hlate,eventually_ge_atTop k₀]
    with j hj hv hc hs' hl hclear hk
  filter_upwards [hj,hv,hc,hs',hl,hstart,hlast,p.installed_box f A z hf,
    p.installed_base f A z hf,hclear,history,Trajectory.Plan.corridor b (Seed.copy W 0) U,
    htop U,Chart.terminal_corridor,Seed.sqrt_defect (u:=u)]
    with i hi he hclock hch hu hstart' h₁ hbox hbase hcl hist hcorr h₆ hterm hdef
  intro hready l hlow hhigh hprev a ha'
  let x := (v.plan i).base+i.width*a
  have hx := hcorr _ hist.some hready.1 a ha'
  have hmass := hbox x hx
  have hshift : |v.measuredShift i a (l+1)| ≤ 2*U+1 := by
    rcases Nat.eq_or_lt_of_le hhigh with hl | hl
    · change l+1 = i.last at hl
      rw [hl,Chart.measuredShift,if_neg (lt_irrefl _)]
      linarith only [ha',hU]
    exact hprev _ (Nat.lt_succ_self _) hl a ha'
  have hpt := (hi hready l hlow hhigh
    hprev (fun n hn hv => hcl _ (hlow.trans hn) hv (fun t h => hprev t (hn.trans_lt h))) a ha').1
  have hbase' := hbase hready
  have h₂ := h₁ hbase' hstart' a ha'
  have h₃ := hclock a ha' (l+1) (Nat.le_succ_of_le hlow) hhigh (fun _ => (h₆ a ha').2.2)
  have h₄ := he 0 (by rw [abs_zero]; exact hU.le)
  rw [mul_zero,add_zero] at h₄
  have h₅ := hch hbase' a ha' hmass h₂ l hlow hhigh h₃
    (h₄ _ (Nat.le_succ_of_le hlow) hhigh) (he a ha' _ (Nat.le_succ_of_le hlow) hhigh) hshift hpt
  exact h₀ l (hk.trans hlow) i hterm hdef hbase' a hmass hhigh h₃
    (fun n hn hn' => h₄ n (hlow.trans hn) (hn'.trans hhigh))
    (fun n hn hn' => he a ha' n (hlow.trans hn) (hn'.trans hhigh))
    (hu hbase' x h₂ l hlow hhigh h₃ h₅)


end Batch
end Critical.Shield.Method.Vary
