import Critical.AlarmReal
import Critical.RecordStationary

/-! Simultaneous translation of the finite tape is measure preserving.
This uses equality of the laws of the continuous fields and requires
no action of torus translations on the white-noise sample space. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

def move (z : UnitTorus) {j : ℕ} (u : Tape j) : Tape j :=
  fun i => Record.Point.translateField z (u i)

theorem field_measurable (z : UnitTorus) : Measurable (Record.Point.translateField z) :=
  (ContinuousMap.continuous_precomp (Z := ℂ)
    (⟨fun x => x-z,continuous_id.sub continuous_const⟩ : C(UnitTorus,UnitTorus))).measurable

theorem move_measurable (z : UnitTorus) (j : ℕ) : Measurable (move z (j := j)) :=
  measurable_pi_lambda _ fun _ => (field_measurable z).comp (measurable_pi_apply _)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)

theorem entry_preserving (z : UnitTorus) (a : ℕ) :
    let μ := (supply P).map (m.entry W φ i r a)
    MeasurePreserving (Record.Point.translateField z) μ μ := by
  cases a with
  | zero =>
    dsimp only
    rw [m.entry_law_zero W φ i r]
    exact φ.measurePreserving_sample_translate W i.positive z
  | succ a =>
    dsimp only
    rw [m.entry_law_succ W φ i r]
    exact m.d.φ.measurePreserving_sample_translate W (Real.sqrt_pos.mpr (r.pos _)) z

theorem tape_preserving (j : ℕ) (z : UnitTorus) :
    let μ := (supply P).map (m.data W φ i r j)
    MeasurePreserving (move z) μ μ := by
  let X (a : Fin (j+2)) := m.entry W φ i r a.val
  let Y (a : Fin (j+2)) := Record.Point.translateField z ∘ X a
  have hx (a) : Measurable (X a) := m.entry_measurable W φ i r _
  have hy (a) : Measurable (Y a) := (field_measurable z).comp (hx a)
  have he (a) : (supply P).map (Y a) = (supply P).map (X a) := by
    unfold Y
    rw [← Measure.map_map (field_measurable z) (hx a)]
    exact (entry_preserving W φ i m r z a.val).map_eq
  have hi : iIndepFun X (supply P) := m.independent_entries W φ i r j
  have hj : iIndepFun Y (supply P) :=
    hi.comp (fun _ => Record.Point.translateField z) (fun _ => field_measurable z)
  refine ⟨move_measurable z j,?_⟩
  rw [Measure.map_map (move_measurable z j) (m.data_measurable W φ i r j)]
  change (supply P).map (fun w a => Y a w) = (supply P).map (fun w a => X a w)
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun a => (hy a).aemeasurable)).mp hj,
    (iIndepFun_iff_map_fun_eq_pi_map (fun a => (hx a).aemeasurable)).mp hi]
  simp_rw [he]

end Critical.Shield.Alarm

