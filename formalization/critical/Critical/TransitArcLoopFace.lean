import Critical.ClockFaceLaw
import Critical.TransitArcLoopAngle
import Critical.TransitArcLoopCancel
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance loopFaceLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Room


local notation "e" => torusOperatorMode 1

theorem loop_at_face (h : g.Room w) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (k l : Grid 4) :
    IdentDistrib (fun z => (Tangent.Cubic.entry ((h.contact hj hy).field z) k l,Tangent.Cubic.entry ((h.contact hj hy).field z) l k))
      (fun z => (Tangent.Cubic.entry (courseField (g.fixedCourse h.pos w.2.1) j y z) k l,
        Tangent.Cubic.entry (courseField (g.fixedCourse h.pos w.2.1) j y z) l k)) ν₀ (supply P) := by
  let i := h.data.i
  let T := m.data W φ i g.grid j
  let hn := g.rolling_good.2.1.1
  let a := Readout.reference h.data
  let b := m.startAt i g.grid B h.data.c h.data.kinetic a hn j j
  let c := h.full_view hj hy
  have he (z : Space Ω) : b.A (T z) = c.b.A z :=
    m.same_start W φ i g.grid B h.data.c h.data.kinetic a hn j j le_rfl z
  have hv (z : Space Ω) : b.V (T z) = c.b.V z := by
    change (m.startAt i g.grid B h.data.c h.data.kinetic a hn j j).V
      (m.data W φ i g.grid j z) =
      (m.live W φ i g.grid B h.data.c h.data.kinetic a hn j).start.V z
    cases j with
    | zero => rfl
    | succ l =>
      exact m.same_potential W φ i g.grid B h.data.c h.data.kinetic a
        hn (l+1) z l (Nat.le_succ l) (fun _ => true)
  obtain ⟨R,hR,hr⟩ := tape_inverse (T:=T) b (c.a.L c.s) c.G
    (fun z => by rw [he]; exact c.inverse z)
  let V (t : Set.range T) := b.V t.val
  let Y (t : Set.range T) := -V t + V t * R t * V t
  let F (t : Set.range T) := (Tangent.Cubic.entry (Y t) k l,Tangent.Cubic.entry (Y t) l k)
  have hm₀ (k l) : Measurable (fun t => Tangent.Cubic.entry (Y t) k l) := by
    have hu (f : UnitTorusL2) : Measurable (fun t => V t f) :=
      (b.meas f).comp measurable_subtype_coe
    have hh := measurable_operator_apply_random R
      (fun u => hR.apply_continuousLinearMap u) (hu (e l))
    exact (innerSL ℂ (e k)).measurable.comp
      ((hu (e l)).neg.add (measurable_operator_apply_random V hu hh))
  have hm : Measurable F := (hm₀ k l).prodMk (hm₀ l k)
  have hf (z : Space Ω) : F (Set.rangeFactorization T z) =
      (Tangent.Cubic.entry (c.field z) k l,Tangent.Cubic.entry (c.field z) l k) := by
    unfold F Y V
    rw [hr,Set.rangeFactorization_coe,hv]
    rfl
  have h₁ : F ∘ (Set.rangeFactorization T ∘ restore W) = (fun z => (Tangent.Cubic.entry ((h.contact hj hy).field z) k l,Tangent.Cubic.entry ((h.contact hj hy).field z) l k)) := by
    funext z
    rw [Function.comp_apply,Function.comp_apply,hf,← c.arc_field,
      ← (h.contact hj hy).arc_field]
    rfl
  have h₂ : F ∘ Set.rangeFactorization T =
      fun z => (Tangent.Cubic.entry (courseField (g.fixedCourse h.pos w.2.1) j y z) k l,
        Tangent.Cubic.entry (courseField (g.fixedCourse h.pos w.2.1) j y z) l k) := by
    funext z
    rw [Function.comp_apply,hf,← c.arc_field]
    change (Tangent.Cubic.entry (arcPotential a (h.stage j) (- -y) z) k l,
      Tangent.Cubic.entry (arcPotential a (h.stage j) (- -y) z) l k) = _
    rw [neg_neg]
    rfl
  rw [← h₁,← h₂]
  exact (image_law (m.data_measurable W φ i g.grid j) (restore_measurable W)
    (m.restore_law W φ i g.grid j)).comp hm


end Room
end Gauge
end Critical.Shield.Method.Vary
