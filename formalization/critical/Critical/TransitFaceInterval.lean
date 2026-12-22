import Critical.TransitFaceBase
import Critical.TransitEndChord
import Critical.TransitBand
import Critical.TransitBandSlope

/-! A small stopped reading controls all entrance meshes at that mass.
For comparing observables only the chart's chosen mesh is needed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitFaceIntervalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Critical.Shooting
variable {c R : ℝ} {D : Set ℝ} {F : ℝ → ℝ}

theorem face_interval (hh : GateWindow W φ m B J R (scale i.last))
    (hi : 1 ≤ i.length) (hj : b.M < J)
    (g : Gauge W φ m.half B i.length)
    (hs : ∀ t ∈ points (b.ends i), Trajectory.Body.Safe (d.s.β/2) J i.length (Trajectory.Body.entry i t))
    (hcut : ∀ t ∈ points (b.ends i), CutSignal (g.sample (Trajectory.Body.entry i t)) P
      R (-d.s.β*scale i.last) (F t))
    (hD : D ⊆ points (b.ends i)) (hu : ∀ t ∈ D, |F t| ≤ R)
    (hc : Record.Corridor i.length i) (hx : |x| ≤ 2*Real.exp (2*i.length)) :
    let v := p.installed f A z J
    v.SafeMasses φ W d B s m J (4*R) (v.terminalPoint i x hc hx) i.last D := by
  intro v
  obtain ⟨hl,hr⟩ := i.dyadic hi
  refine ⟨fun t ht => box_width φ b i hj (hD ht),?_⟩
  intro t ht hn w
  have he := hs t (hD ht)
  have hm := gate_entry (u := w) (hn := hn) g he.toInside hr.le
  have hp := hh.signal_prefix hl hr.le g he (hcut t (hD ht)) (hu t ht) hm (final_radius _).le
  simp only [Chart.terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one]
  exact hp

theorem face_mean (hh : GateWindow W φ m B J R (scale i.last))
    (hi : 1 ≤ i.length)
    (g : Gauge W φ m.half B i.length)
    (hs : Trajectory.Body.Safe (d.s.β/2) J i.length (Trajectory.Body.entry i c))
    (hcut : CutSignal (g.sample (Trajectory.Body.entry i c)) P R (-d.s.β*scale i.last) x)
    (hu : |x| ≤ R)
    (hn : 0 < (⌊i.length⌋₊:ℝ)) (hw : Nonempty (Mesh s.setup (scale i.last) (micro (2+1) B i)))
    (hk : GateLinks W φ m B i.length) (hf : FaceBox W φ m B (4*R) b i)
    (hc : c ∈ points (b.ends i)) (hmass : |c| ≤ 2*Real.exp (2*i.length)) :
    let v := p.installed f A z J
    |x - Real.exp (-d.s.β*scale i.last)^2 *
      v.physicalMean φ W d B s m (v.radialChoice d B s) i.last i 1 c / i.variance| ≤ R/24 := by
  intro v
  obtain ⟨hl,hr⟩ := i.dyadic hi
  have hG : matrixCube (1 : KineticMatrix) (1/8) := by
    intro l k
    rw [sub_self,abs_zero]
    norm_num
  rw [v.physical_terminal φ W d B s m i.last i hG hn hw c (i.y/i.length-1)
    (Seed.point_mass rfl hmass)]
  let w := v.radialChoice d B s i.last i hw
  have hm := gate_entry (u := w) (hn := hn) g hs.toInside hr.le
  exact hh.signal_price hl hr.le g hs hcut hu hm (final_radius _) (hf hn w c hc) hk

end Batch
end Critical.Shield.Method.Vary
