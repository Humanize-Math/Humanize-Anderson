import Critical.ClockFrozenComplete
import Critical.MeterDiagonal
import Critical.TransitLensMotion
import Critical.MeterScalar

/-! Physical modes at a specified face, including observations after an insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance faceLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem law_at_face (h : g.Room w) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (k : Grid 4) :
    IdentDistrib (fun z => obs k ((h.contact hj hy).field z))
      (fun z => obs k (courseField (g.fixedCourse h.pos w.2.1) j y z)) ν₀ (supply P) := by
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
  let e := torusOperatorMode 1 k
  let F (t : Set.range T) := obs k (-V t + V t * R t * V t)
  have hm : Measurable F := by
    have hu (f : UnitTorusL2) : Measurable (fun t => V t f) :=
      (b.meas f).comp measurable_subtype_coe
    have hh := measurable_operator_apply_random R
      (fun u => hR.apply_continuousLinearMap u) (hu e)
    exact Complex.continuous_re.measurable.comp ((innerSL ℂ e).measurable.comp
      ((hu e).neg.add (measurable_operator_apply_random V hu hh)))
  have hf (z : Space Ω) : F (Set.rangeFactorization T z) = obs k (c.field z) := by
    unfold F V
    rw [hr,Set.rangeFactorization_coe,hv]
    rfl
  have h₁ : F ∘ (Set.rangeFactorization T ∘ restore W) = (fun z => obs k ((h.contact hj hy).field z)) := by
    funext z
    rw [Function.comp_apply,Function.comp_apply,hf,← c.arc_field,
      ← (h.contact hj hy).arc_field]
    rfl
  have h₂ : F ∘ Set.rangeFactorization T =
      fun z => obs k (courseField (g.fixedCourse h.pos w.2.1) j y z) := by
    funext z
    rw [Function.comp_apply,hf,← c.arc_field]
    change obs k (arcPotential a (h.stage j) (- -y) z) = _
    rw [neg_neg]
    rfl
  rw [← h₁,← h₂]
  exact (image_law (m.data_measurable W φ i g.grid j) (restore_measurable W)
    (m.restore_law W φ i g.grid j)).comp hm


end Room
end Gauge
end Critical.Shield.Method.Vary
