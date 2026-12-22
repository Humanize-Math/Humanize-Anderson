import Critical.TransitVisible
import Critical.TransitBandEdges

/-! The two comparisons on a mass interval only need exact
readings at the already guarded vertices. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGuardSideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem BandEdges.visible_stable (h : p.BandEdges f A z u J ((3/2)*R) U)
    (htop : p.SoundTop f A z J u)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hb : 0 < B) (hU : 0 < U)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hm : ∀ v, p.Mounted v u J A f) (hp : p.Visible f A z u U J)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J T rates e (|m.badRate|+12))
    (hj : 1 ≤ J) (hr : 0 < R) (hJ : Half.threshold φ 2 B ((3/2)*R) < J-1) (ha : 4*((3/2)*R) < T)
    (norms : Collar.normalized m) (hη : z.η < 1/512)
    (hstart : ∀ᶠ i in Cutoff.approach u,
      (p.installed f A z J).FirstStart φ W d B s m ((3/2)*R) i)
    (hclose : ∀ᶠ j in atTop, (p.installed f A z J).Closeness φ W d B s m R j) :
    p.Stable f A z u J U := by
  let v := p.installed f A z J
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,?_⟩
  have hseg := v.end_segments φ W d B s m hb norms hs data z.pos hη
  have hgap := v.band_start φ W d B s m u U z.pos hseg
  have hside := v.band_side φ W d B s m z.decay hgap hclose
  have hinit := v.started_last φ W d B s m data le_rfl hj (by positivity) hJ ha hs u U
  have hline := v.side_lines φ W d B s m data le_rfl hj (by positivity) hJ ha hs hb norms
    z.pos hη z.decay u U
  filter_upwards [hh,p.exact_of_guard f A z hb hm,
    p.clock_of_guard f A z u,hside,hline,hp] with j hj hv hc hs' hln hq
  filter_upwards [hj,hv,hc,hs',hstart,p.installed_box f A z hf,
    p.installed_base f A z hf,hinit,history,Trajectory.Plan.corridor b (Seed.copy W 0) U,
    htop U,hln,hq] with i hi he hclock hch hstart' hbox hbase hlast hist hcorr h₆ hlines hq'
  intro hready l hlow hhigh hprev a ha' x
  obtain ⟨hc,hg,_⟩ := hq' l hlow hhigh hprev
  have hclear (n) (hn : l ≤ n) (hu : n < i.last) (a) (ha : |a| ≤ U) :=
    (hc n hn hu a ha).1
  have hx := hcorr _ hist.some hready.1 a ha'
  have hmass := hbox x hx
  have hshift : |v.measuredShift i a (l+1)| ≤ 2*U+1 := by
    rcases Nat.eq_or_lt_of_le hhigh with hl | hl
    · change l+1 = i.last at hl
      rw [hl,Chart.measuredShift,if_neg (lt_irrefl _)]
      linarith only [ha',hU]
    exact hprev _ (Nat.lt_succ_self _) hl a ha'
  have hz : |(0:ℝ)| ≤ U := by rw [abs_zero];exact hU.le
  have h₀ := (hi hready l hlow hhigh hprev hclear 0 hz).1
  obtain ⟨hpt,hreset⟩ := hi hready l hlow hhigh hprev hclear a ha'
  have hbase' := hbase hready
  have hgu := hg (l+1) (Nat.le_succ l) hhigh
  have h₃ := hclock x (l+1) (Nat.le_succ_of_le hlow) hhigh (hgu a ha') (fun _ => (h₆ a ha').2.2)
  have h₄ := he _ _ (Nat.le_succ_of_le hlow) hhigh (hgu 0 hz)
  have h₅ := he _ _ (Nat.le_succ_of_le hlow) hhigh (hgu a ha')
  rw [mul_zero,add_zero] at h₄ h₀
  have hside' := hch hbase' a ha' hmass (hlast hbase' hstart' a ha') l hlow hhigh h₃
    h₄ h₅ hshift h₀ hpt
  exact ⟨hlines hbase' hstart' a ha' hmass l hlow hhigh h₃ h₄ h₅ hshift hside',hreset⟩


end Batch
end Critical.Shield.Method.Vary
