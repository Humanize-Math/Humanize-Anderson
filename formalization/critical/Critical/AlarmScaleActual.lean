import Critical.AlarmScaleRun
import Critical.AlarmEndBottom

/-! No regularity conditions on random paths need to be supplied.
The screened equation and its samplewise operator derivative on
each arc give all assumptions of the integral transport theorem. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance scaleActualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : v.Retained) {n j : ℕ} {d k e : ℝ}
local notation "μ" => (law P : Measure (Space Ω))
local notation "t" => r.logRadius

def restrictArc (j : ℕ) := Force.fixTime (t j) (t (j+1))

theorem actual_segment (h : v.p.Origin W φ L B) (hj : j ≤ r.k) :
    Force.Segment (r.field j ∘ r.restrictArc j) (r.velocity j ∘ r.restrictArc j)
      (t j) (t (j+1)) := by
  obtain ⟨G,hG,hk,ha⟩ := h.reference j
  have hd : (v.p.pre j).ref.D = v.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
  have ho := r.ordered j hj
  have hb := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
  have hV := h.bounded j ((hj.trans r.prior).trans v.inside.le)
  let K := fieldCost (q.setup.potential/micro L B v.p.i) (radiusTime (t (j+1))) q.setup.δ
  have hsize (x : ℝ) (hx : x ∈ Icc (t j) (t (j+1))) (z : Space Ω) :
      ‖r.field j x z‖ ≤ K := r.bound_field h.regular hj hb hV hx z
  refine ⟨Force.Windowed.of_interval ho _ (fun _ hx => r.measurable_field h.regular hj hx)
    (r.field_cont h.regular hj hd) ⟨K,hsize⟩,
    Force.Windowed.of_interval ho _ (fun _ hx => r.measurable_velocity h.regular hj hx)
    (r.velocity_cont h.regular hj hd) ?_,?_⟩
  · refine ⟨K*(2*radiusTime (t (j+1)))*K,fun x hx z => ?_⟩
    have hh := hsize x hx z
    have hp := (norm_nonneg _).trans hh
    have hc := norm_connector v.p.a (r.upper_time hx)
    rw [velocity]
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hh hc (norm_nonneg _) hp)) hh (norm_nonneg _)
      (mul_nonneg hp ((norm_nonneg _).trans hc)))
  · intro x hx z
    rw [Function.comp_apply,restrictArc,Force.fixTime_same (Ioo_subset_Icc_self hx)]
    refine (r.field_deriv h.regular hj hd hx z).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with s hs
    rw [Function.comp_apply,Force.fixTime_same hs]

structure Sources (n : ℕ) (d k e : ℝ) : Prop where
  hd : 0 ≤ d
  hk : 0 ≤ k
  he : 0 ≤ e
  order : 3 ≤ n
  initial : Force.loadAt μ (r.field 0 (t 0)) n (t 0) ≤ d * Force.scaling n (t 0)
  speed : ∀ j ≤ r.k, ∀ x ∈ Icc (t j) (t (j+1)),
    Force.Production μ (r.field j x) (r.velocity j x) n x k
  jumps : ∀ j < r.k, Force.rangeAt μ (r.field (j+1) (t (j+1))) (r.field j (t (j+1)))
    n (t (j+1)) ≤ e * Force.scaling n (t (j+1))

variable {r}

theorem Sources.schedule (s : r.Sources n d k e) (h : v.p.Origin W φ L B) :
    Force.Schedule μ (fun j => r.field j ∘ r.restrictArc j)
      (fun j => r.velocity j ∘ r.restrictArc j) r.logRadius r.k n d k e := by
  refine ⟨s.hd,s.hk,s.he,s.order,r.ordered,fun _ => r.actual_segment h,?_,?_,?_⟩
  · have hh : t 0 ∈ Icc (t 0) (t (0+1)) := ⟨le_rfl,r.ordered 0 (Nat.zero_le _)⟩
    rw [Function.comp_apply,restrictArc,Force.fixTime_same hh]
    exact s.initial
  · intro j hj x hx
    simp only [Function.comp_apply,restrictArc,Force.fixTime_same hx]
    exact s.speed j hj x hx
  · intro j hj
    simp only [Function.comp_apply,restrictArc,Force.fixTime_same (r.outgoing hj),
      Force.fixTime_same (r.incoming hj)]
    exact s.jumps j hj

theorem Sources.charge (s : r.Sources n d k e) (h : v.p.Origin W φ L B)
    (hj : j ≤ r.k) {x : ℝ} (hx : x ∈ Icc (t j) (t (j+1))) :
    Force.cost 0 x (Force.tensor (I := Fin n) μ (r.field j x) x) ≤ d+(n:ℝ)*k+r.k*e := by
  have he := (s.schedule h).charge j hj x hx
  rwa [Function.comp_apply,restrictArc,Force.fixTime_same hx] at he

end Critical.Shield.Alarm.Visit.Retained
