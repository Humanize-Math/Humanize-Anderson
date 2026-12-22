import Critical.ClockFaceLaw
import Critical.TransitFlatIdentity
import Critical.TransitFlatLast

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fixedEdgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem face_integrable (h : g.Room w) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (k : Grid 4) :
    Integrable (fun z => obs k ((h.contact hj hy).field z)) ν₀ := by
  let c := h.contact hj hy
  let e := torusOperatorMode 1 k
  let K := |q.setup.potential/g.startTime|
  have hm : Measurable (fun z => obs k (c.field z)) :=
    Complex.continuous_re.measurable.comp
      ((innerSL ℂ e).measurable.comp (c.field_meas e))
  refine (integrable_const (‖e‖*((K+K*(c.S/β)*K)*‖e‖))).mono' hm.aestronglyMeasurable ?_
  refine .of_forall fun z => ?_
  change ‖(⟪e,c.field z e⟫_ℂ).re‖ ≤ _
  rw [Real.norm_eq_abs]
  exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left (c.field_bound (abs_nonneg _)
      (fun z => (h.bounded hj (restore W z)).trans (le_abs_self _)) e z) (norm_nonneg _))

theorem face_height (h : g.Room (-A,x,0)) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) :
    heightAt (g.sample x) P j y =
      radiusTime y * ∫ z, obs 0 ((h.contact hj hy).field z) ∂ν₀ := by
  have he {t : ℝ} (ht : 0 < t) (ha : t = A) :
      g.fixedCourse ht x = g.sample x := by
    subst t
    exact g.fixed_at_base x
  have hh := (h.law_at_face hj hy 0).integral_eq
  rw [show g.fixedCourse h.pos ((-A,x,(0:State)) : Input).2.1 = g.sample x
    from he _ (neg_neg A)] at hh
  rw [hh]
  rfl

theorem jump_integral (h : g.Room (-A,x,0)) (hj : j < g.grid.k)
    (ht : g.grid.logPoint (j+1) = -β*A) :
    let hl : -β*A ∈ g.grid.arc j := by rw [← ht]; exact g.grid.arc_right j
    let hr : -β*A ∈ g.grid.arc (j+1) := by rw [← ht]; exact g.grid.arc_left _
    g.jumpAt j x = radiusTime (-β*A) *
      ∫ z, obs 0 (((h.contact hj hr).field z) - ((h.contact hj.le hl).field z)) ∂ν₀ := by
  intro hl hr
  rw [jumpAt,h.face_height hj hr,h.face_height hj.le hl,← mul_sub]
  simp_rw [map_sub]
  rw [integral_sub (h.face_integrable hj hr 0) (h.face_integrable hj.le hl 0)]

end Room
end Gauge
end Critical.Shield.Method.Vary
