import Critical.TransitPairFibreRead


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitPairPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {y : Record.Box} {a c R : ℝ} {D : Set ℝ} {F : ℝ → ℝ}

theorem pair_price
    (box : PairBox W φ m B J R j (y.point (j+1) 2 (by norm_num)))
    (hw : GateWindow W φ m B J (2*R) (scale j))
    (hk : GateLinks W φ m B (scale (j+1)))
    (g : Gauge W φ m.half B (scale (j+1)))
    (hc : |c| ≤ 2*Real.exp (2*scale (j+1)))
    (ht : |c-1| < J*(y.point (j+1) 2 (by norm_num)).g^2/(y.point (j+1) 2 (by norm_num)).i.ε^2)
    (hx : Trajectory.Body.Safe (d.s.β/2) J (scale (j+1)) (massFibre (j+1) y c))
    (hs : CutSignal (g.sample (massFibre (j+1) y c)) P (2*R) (-d.s.β*scale j) u)
    (hu : |u| ≤ 2*R) :
    let v := p.installed f A z J
    let w := v.point (j+1) y
    |u - Real.exp (-d.s.β*scale j)^2 *
      v.physicalMean φ W d B s m (v.radialChoice d B s) j w.i w.G c / w.i.variance| ≤ 2*R/24 := by
  intro v w
  rw [v.physical_terminal φ W d B s m j w.i (matrixCube_of_upper w.symm w.cube) box.positive
    box.mesh c (w.i.y*Real.sqrt w.G.det/scale (j+1)-1) (Seed.point_mass w.size.length hc)]
  let r := v.radialChoice d B s j w.i box.mesh
  have hp := pair_prefix hw hc hx hs hu j le_rfl
  have hm : scale (j+1) ≤ 2*scale j := by rw [scale_succ,mul_comm]
  exact hw.signal_price (scale_mono (Nat.le_succ j)) hm g hx hs hu
    (g.fibre_mate (z:=y) hm hc (hn:=box.positive) (r:=r))
    (final_radius _) (box.faces c hc ht hp box.positive r) hk

theorem pair_safe
    (hw : GateWindow W φ m B J (2*R) (scale j))
    (g : Gauge W φ m.half B (scale (j+1)))
    (hc : ∀ c ∈ D, |c| ≤ 2*Real.exp (2*scale (j+1)))
    (ht : ∀ c ∈ D, |c-1| < J*(y.point (j+1) 2 (by norm_num)).g^2/(y.point (j+1) 2 (by norm_num)).i.ε^2)
    (hx : ∀ c ∈ D, Trajectory.Body.Safe (d.s.β/2) J (scale (j+1)) (massFibre (j+1) y c))
    (hs : ∀ c ∈ D, CutSignal (g.sample (massFibre (j+1) y c)) P (2*R) (-d.s.β*scale j) (F c))
    (hu : ∀ c ∈ D, |F c| ≤ 2*R) (l : ℕ) (hl : j ≤ l) :
    let v := p.installed f A z J
    v.SafeMasses φ W d B s m J (4*(2*R)) (v.point (j+1) y) l D :=
  ⟨ht,fun t h => pair_prefix hw (hc t h) (hx t h) (hs t h) (hu t h) l hl⟩

end Batch
end Critical.Shield.Method.Vary
