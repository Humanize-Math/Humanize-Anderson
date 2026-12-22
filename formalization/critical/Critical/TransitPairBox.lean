import Critical.TransitPairFace
import Critical.TransitGatePhysical
import Critical.TransitBandLine
import Critical.TransitGatePairAdjustment

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPairBoxInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {rates : Contact.Rates}

def LiftPoint (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ) (j : ℕ)
    (w : Record.Point (scale (j+1)) 2) (c : ℝ) : Prop :=
  |c| ≤ 2*Real.exp (2*scale (j+1)) ∧
  Half.One W φ m ((3/2)*R) (2+1) B (scale j) w.i c
    (w.i.y*Real.sqrt w.G.det/scale (j+1)-1) (matrixCube_of_upper w.symm w.cube)

def PairPrefix (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ) (j : ℕ)
    (w : Record.Point (scale (j+1)) 2) (c : ℝ) : Prop :=
  Trajectory.Chart.RunsIn W φ (BeforeCap (m:=m) P (4*(2*R))) (2+1) B (scale j) w.i c
    (w.i.y*Real.sqrt w.G.det/scale (j+1)-1) (matrixCube_of_upper w.symm w.cube)

structure PairBox (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) (j : ℕ)
    (w : Record.Point (scale (j+1)) 2) : Prop where
  positive : 0 < (⌊w.i.length⌋₊:ℝ)
  mesh : Nonempty (Mesh q.setup (scale j) (micro (2+1) B w.i))
  start : ∀ c, LiftPoint W φ m B R j w c →
    |c-1| < J*w.g^2/w.i.ε^2 ∧ PairPrefix W φ m B R j w c
  faces : ∀ c, |c| ≤ 2*Real.exp (2*scale (j+1)) → |c-1| < J*w.g^2/w.i.ε^2 →
    PairPrefix W φ m B R j w c →
    ∀ hn r, GateFace W φ m B (4*(2*R))
      (physical W φ m (2+1) B (scale j) w.i c
        (w.i.y*Real.sqrt w.G.det/scale (j+1)-1) (matrixCube_of_upper w.symm w.cube) hn r)

namespace Batch
open Trajectory.Chart
variable {α : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {e : TailRange}

theorem pair_boxes
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12)) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ w : Record.Point (scale (j+1)) 2,
      v.ShortClock w → PairBox W φ m B J b.B j w := by
  intro v
  obtain ⟨D,hD⟩ := hs s
  have hr : 0 < (3/2)*b.B := by linarith only [b.pos.1]
  have hl : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  filter_upwards [v.short_probes φ W d B s m hs J (4*(2*b.B)),
    scale_tendsto.eventually (eventually_ge_atTop D),hl.eventually data.last,
    hl.eventually (v.started_room φ W d B s m data le_rfl hj hr hJ)] with
    j hprobe h₁ hlast hroom w hc
  have hL := scale_mono (Nat.le_succ j)
  have hu : scale (j+1) ≤ 2*scale j := by rw [scale_succ,mul_comm]
  have ht := (hD _ h₁ w.i (hL.trans w.size.length.ge)
    (w.size.length.le.trans hu) w.size.strength).1
  refine ⟨ht.good.2.1.1,ht.grid_exists,?_,?_⟩
  · intro c ha
    let y : Record.Point (scale (j+1)) 2 := { w with c := c, mass := ha.1 }
    obtain ⟨_,hm,hb⟩ := hroom y j hu hc ha.2
    refine ⟨hm c (by change |c-c| ≤ 1; simp),?_⟩
    intro hn r i hi he t hmem
    exact (hb j le_rfl hn r i hi he t hmem).trans
      (mul_lt_mul_of_pos_right (by linarith only [b.pos.1]) w.i.variance_pos)
  intro c ha hb hf hn r _
  have hy : v.SafeMasses φ W d B s m J (4*(2*b.B)) w j {c} := by
    refine ⟨?_,?_⟩ <;> rintro t rfl
    · exact hb
    exact hf
  have hv := hprobe w hL hu hc {c} (by rintro t rfl;exact ha) hy c rfl hn r
  have hs' := hlast w.size.length hv
  refine ⟨data.bounds.origin _ hv,hs'.1,?_⟩
  intro l h₀
  exact (hs'.2 l h₀).trans_eq (congrArg (fun x : ℝ => (x⁻¹)^3) w.size.length.symm)

end Batch
end Critical.Shield.Method.Vary
