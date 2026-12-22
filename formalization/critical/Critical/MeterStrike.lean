import Critical.MeterActivity
import Critical.RadialDecision

/-! Strict simultaneous failure is Borel. The union over all possible
centers is open in the norm image of the potential. No continuity of
the test bank as a function of the center is needed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

namespace Strike
variable {T : Type} [MeasurableSpace T]
  (b : Sample T) (a : RealAxis.HeatSymbol) (v : Probes) {t δ : ℝ} (r R H : ℝ)

def zone (b : Sample T) (a : RealAxis.HeatSymbol) (v : Probes) (t δ r R H : ℝ) : Set T :=
  {z | ∃ y : UnitTorus,
    Screen.rayleigh a (Screen.form (b.A z)) t (testing r y) < 6*δ ∧
    v.run b a t R z y < 2*H}

private theorem zone_open {Y : Type} [TopologicalSpace Y] (b : Y → Sample Unit)
    (ht : 0 < t) (hd : 0 < δ) (hg : ∀ x, Screen.Lower a (Screen.form ((b x).A ())) t δ)
    (hc : Continuous (fun x => (b x).V ())) (he : ∀ x y, (b x).ref.D = (b y).ref.D) :
    IsOpen {x | () ∈ zone (b x) a v t δ r R H} := by
  have hh (y : UnitTorus) : IsOpen {x |
      Screen.rayleigh a (Screen.form ((b x).A ())) t (testing r y) < 6*δ ∧
        v.run (b x) a t R () y < 2*H} := by
    have hf : Continuous (fun x => v.run (b x) a t R () y) := by
      apply continuous_iff_continuousOn_univ.mpr
      apply score_smooth.continuous.comp_continuousOn
      refine continuousOn_pi.mpr fun i => VaryMass.by_norm hc.continuousOn
        (t*‖v.p i y‖^2/δ^2) ?_
      intro x _ z _
      exact VaryMass.reading_two ht hd (he x z) () _ _ (hg x) (hg z)
    have hr : Continuous (fun x =>
        Screen.rayleigh a (Screen.form ((b x).A ())) t (testing r y)) :=
      continuous_iff_continuousOn_univ.mpr (VaryMass.by_norm hc.continuousOn t
        (fun x _ z _ => VaryMass.rayleigh_two a ht (he x z) r () y))
    exact (isOpen_lt hr continuous_const).inter (isOpen_lt hf continuous_const)
  convert isOpen_iUnion hh using 1
  ext x
  simp only [mem_iUnion,mem_setOf_eq,zone]

theorem zone_meas (ht : 0 < t) (hd : 0 < δ)
    (hg : ∀ z, Screen.Lower a (Screen.form (b.A z)) t δ)
    (hm : StronglyMeasurable b.V) : MeasurableSet (zone b a v t δ r R H) := by
  classical
  let U := Set.range b.V
  let f (x : U) : T := x.property.choose
  let c (x : U) : Sample Unit := restrictSample (measurable_const (a := f x)) b
  have h₁ (x : U) : (c x).V () = x.val := x.property.choose_spec
  have hc : Continuous (fun x => (c x).V ()) := continuous_subtype_val.congr fun x => (h₁ x).symm
  have ho := zone_open a v r R H c ht hd (fun x => hg (f x)) hc (fun _ _ => rfl)
  letI : MeasurableSpace UnitTorusOperator := borel _
  letI : BorelSpace UnitTorusOperator := ⟨rfl⟩
  let g : T → U := fun z => ⟨b.V z,mem_range_self z⟩
  have hf : Measurable g := hm.measurable.subtype_mk
  convert ho.measurableSet.preimage hf using 1
  ext z
  have he : (c (g z)).A () = b.A z := by
    ext u : 1
    rw [Sample.apply,Sample.apply,h₁]
    rfl
  change _ ↔ () ∈ zone (c (g z)) a v t δ r R H
  simp only [zone,mem_setOf_eq,Probes.run,he]

end Strike
end Gauge
end Critical.Shield.Method.Vary
