import Critical.TransitGateCutPrices
import Critical.TransitResetTests

/-! Remove the two cut comparisons from the tests on the returned trajectory. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitGateWideChordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


def WideChord (J A : ℝ) (i : Cutoff) (x : ℝ) (j : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  let r := q.point (j+1) (z (j+1))
  let y := q.trackMass (q.align φ W d B s m) i x (j+1)
  q.FitPair φ W d B s m J A j (p (j+1)) (z (j+1)) ∧
  (q.physicalMean φ W d B s m (q.radialChoice d B s) (j+1) r.i r.G y =
    q.localMean φ W d B s m (j+1) (p (j+1)) →
    let F := q.physicalMean φ W d B s m (q.radialChoice d B s) j r.i r.G
    let ε := Real.exp (-(8*(2*q.massRate))*scale j)
    |q.localMean φ W d B s m j (p j) - F y| ≤ ε ∧
    (j+1 = i.last → |q.localMean φ W d B s m j (z j) - F r.c| ≤ ε))

end Critical.Trajectory.Chart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideChordsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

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



def WideChords (rates : Contact.Rates) (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let T := 4*(2*b.B)
  8*(2*z.σ) < min (r.c/2) (d.s.β/120) ∧
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (v.plan i).Ready → ∀ x l, j ≤ l → l < i.last →
      (p.registered f A z J).valid i x (l+1) → v.Guard i x (l+1) →
      v.Launches φ W s.half.half m.half.half i x (l+1) B (Outer.threshold φ + 1) rates →
      p.Present f A i x l →
          v.ShortClock (v.point (l+1) (v.record i x (l+1))) →
          v.WideChord φ W d B s m J T i x l


variable {p f A z} {u : ℝ} {rates : Contact.Rates}


theorem WideChords.segment (h : p.WideChords f A z rates u J)
    (hcut : p.CutPrices f A z J (8*(2*z.σ)) u rates) :
    p.SegmentChords f A z rates u J := by
  let v := p.installed f A z J
  have hh : 0 < 8*(2*z.σ) := by linarith only [z.decay]
  obtain ⟨hl,hu⟩ := lt_min_iff.mp h.1
  refine ⟨lt_min (by linarith only [hl,hh]) hu,?_⟩
  filter_upwards [h.2] with j hj
  filter_upwards [hj,hcut] with i hi hcut
  intro hr x l hj hl hv hg hgo hp hc
  have h₀ := hi hr x l hj hl hv hg hgo hp hc
  refine ⟨h₀.1,h₀.2,?_⟩
  intro he hi hx
  rw [he] at hgo ⊢
  obtain ⟨h₁,h₂⟩ := hcut
  have h₃ := h₂ x l he hgo hp
  have hle : Real.exp (-(8*(2*z.σ))*scale i.last)/4 ≤
      Real.exp (-(8*(2*z.σ))*scale l) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (scale_mono hl.le) (neg_nonpos.mpr hh.le)))
    linarith only [Real.exp_pos (-(8*(2*z.σ))*scale i.last)]
  exact ⟨le_trans h₁ hle,le_trans h₃ hle⟩

end Batch
end Critical.Shield.Method.Vary
