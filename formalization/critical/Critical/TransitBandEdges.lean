import Critical.TransitEdges
import Critical.TransitBandSide

/-! A common pair of cutoff and kinetic matrix needs no separate
mass separation test along any of the surviving shots. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBandEdgeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def BandEdges (u J R U : ℝ) : Prop :=
  let v := p.installed f A z J
  ∃ C : ℝ, 7 ≤ C ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (v.plan i).Ready →
      ∀ l, j ≤ l → l < i.last →
        (∀ n, l < n → n < i.last → ∀ a : ℝ, |a| ≤ U → |v.measuredShift i a n| ≤ 2*U+1) →
        (∀ n, l ≤ n → n < i.last → ∀ a : ℝ, |a| ≤ U →
          p.Cleared z J i ((v.plan i).base+i.width*a) n) →
        ∀ a : ℝ, |a| ≤ U →
          let x := (v.plan i).base+i.width*a
          v.LooseSide φ W d B s m R i x l ∧
          RealAxis.Resets φ (Seed.copy W 0) (v.vertex φ (Seed.copy W 0) i x l)
            (v.vertex φ (Seed.copy W 0) i x (l+1)) (scale l) C v.rate

variable {p f A z} [StandardBorelSpace Ω] [Nonempty Ω]

theorem BandEdges.edges (h : p.BandEdges f A z u J ((3/2)*R) U)
    (htop : p.SoundTop f A z J u)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hb : 0 < B) (hU : 0 < U)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hm : ∀ v, p.Mounted v u J A f) (hp : (p.installed f A z J).SinglePath u)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J T rates e (|m.badRate|+12))
    (hj : 1 ≤ J) (hr : 0 < R) (hJ : Half.threshold φ 2 B ((3/2)*R) < J-1) (ha : 4*((3/2)*R) < T)
    (norms : Collar.normalized m) (hη : z.η < 1/512)
    (hstart : ∀ᶠ i in Cutoff.approach u,
      (p.installed f A z J).FirstStart φ W d B s m ((3/2)*R) i)
    (hclose : ∀ᶠ j in atTop, (p.installed f A z J).Closeness φ W d B s m R j) :
    p.Edges f A z u J ((3/2)*R) U := by
  let v := p.installed f A z J
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,?_⟩
  have hseg := v.end_segments φ W d B s m hb norms hs data z.pos hη
  have hgap := v.band_start φ W d B s m u U z.pos hseg
  have hside := v.band_side φ W d B s m z.decay hgap hclose
  have hinit := v.started_last φ W d B s m data le_rfl hj (by positivity) hJ ha hs u U
  filter_upwards [hh,p.installed_exact f A z hb hU hm hp,
    p.installed_clock f A z hU hp,hside] with j hj hv hc hs'
  filter_upwards [hj,hv,hc,hs',hstart,p.installed_box f A z hf,
    p.installed_base f A z hf,hinit,history,Trajectory.Plan.corridor b (Seed.copy W 0) U,
    htop U] with i hi he hclock hch hstart' hbox hbase hlast hist hcorr h₆
  intro hready l hlow hhigh hprev hclear a ha' x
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
  have h₃ := hclock a ha' (l+1) (Nat.le_succ_of_le hlow) hhigh (fun _ => (h₆ a ha').2.2)
  have h₄ := he 0 hz
  rw [mul_zero,add_zero] at h₄ h₀
  exact ⟨hch hbase' a ha' hmass (hlast hbase' hstart' a ha') l hlow hhigh h₃
    (h₄ _ (Nat.le_succ_of_le hlow) hhigh) (he a ha' _ (Nat.le_succ_of_le hlow) hhigh)
    hshift h₀ hpt,hreset⟩


end Batch
end Critical.Shield.Method.Vary
