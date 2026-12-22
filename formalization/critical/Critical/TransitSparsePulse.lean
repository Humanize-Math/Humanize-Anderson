import Critical.TransitSparseMeanPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparsePulseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse
open Tangent.Even
open scoped ENNReal
local notation "μ" => (volume : Measure UnitTorus)

/-- A bound for the spatial response to a single heat pulse. The profile
can depend on the cell. Its integral, rather than its supremum, enters
the estimate. -/
structure Pulse (P : ProbabilityMeasure Ω) (S : Set Ω) (n : ℕ) (B : ℝ) where
  pos : 0 ≤ B
  order : 0 < n
  κ : UnitTorus → ℝ
  kernel : Measurable κ
  finite : Integrable κ (μ)
  nonneg : ∀ x, 0 ≤ κ x
  mass : (∫ x, κ x ∂μ) ≤ 1
  X : Ω × UnitTorus → UnitTorus → ℝ
  joint : Measurable (Function.uncurry X)
  sign : ∀ z x u, 0 ≤ X (z,x) u
  bounded : ∀ z, ∃ d : ℝ, ∀ x u, X (z,x) u ≤ d
  moment : ∀ x u, eLpNorm (fun z => X (z,x) u) ((2*n : ℕ):ℝ≥0∞)
    ((P:Measure Ω).restrict S) ≤ ENNReal.ofReal B

namespace Pulse
variable {S : Set Ω} {n : ℕ} (p : Pulse P S n B)
local notation "ν" => (Measure.restrict (P : Measure Ω) S)

def reference (p : Pulse P S n B) := (μ).withDensity (fun x => ENNReal.ofReal (p.κ x))

theorem total : (p.reference : Measure UnitTorus) univ = ENNReal.ofReal (∫ u, p.κ u ∂μ) := by
  rw [reference,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal p.finite (ae_of_all _ p.nonneg)]

theorem probability : p.reference.real univ ≤ 1 := by
  rw [measureReal_def,p.total,ENNReal.toReal_ofReal (integral_nonneg p.nonneg)]
  exact p.mass

instance : IsFiniteMeasure p.reference := ⟨p.total.trans_lt ENNReal.ofReal_lt_top⟩

def row (E : Set UnitTorus) (z : Ω) (x : UnitTorus) := rms E (p.X (z,x))

theorem row_meas (E : Set UnitTorus) : Measurable (Function.uncurry (p.row E)) := by
  have hh : StronglyMeasurable (fun z : Ω × UnitTorus =>
      ∫ u in E, (p.X z u)^2 ∂μ) :=
    (p.joint.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'
  exact measurable_const.mul hh.measurable.sqrt

theorem limit (E : Set UnitTorus) (z : Ω) : ∃ d : ℝ, ∀ x, p.row E z x ≤ d := by
  obtain ⟨d,hd⟩ := p.bounded z
  exact ⟨d,fun x => rms_le E (p.sign z x) (hd x)⟩

theorem measurable_X (x : UnitTorus) : Measurable (fun v : Ω × UnitTorus =>
    p.X (v.1,x) v.2) :=
  p.joint.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

def response (E : Set UnitTorus) (z : Ω) := ∫ x, p.row E z x ∂p.reference

theorem response_nn (E : Set UnitTorus) (z : Ω) : 0 ≤ p.response E z :=
  integral_nonneg fun _ => rms_nn _ _

theorem response_bound (E : Set UnitTorus) : Bound ν (2*n) (p.response E) B := by
  refine ⟨p.pos,(p.row_meas E).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable,?_⟩
  have hi := Shield.Density.integrate_restricted (P:=P) (E:=S) p.reference
    (p.row E) (p.row_meas E) (fun _ _ => rms_nn _ _) p.pos (p.limit E)
    (mul_pos (by decide : 0 < 2) p.order) (fun x =>
      rms_moment E (fun z => p.X (z,x)) (p.measurable_X x) (fun z => p.sign z x)
        (fun z => by obtain ⟨d,hd⟩ := p.bounded z; exact ⟨_,hd x⟩) p.pos p.order (p.moment x))
  exact hi.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left p.pos p.probability))

end Pulse
end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
