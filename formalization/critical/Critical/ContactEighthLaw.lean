import Critical.ContactEighthPoints
import Critical.ContactQuarterTape
import Mathlib.Probability.IdentDistrib

/-! The two noise spaces read the same random field from the same
finite set of inputs. This includes the post-insertion endpoint. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Topology RealAxis.HeatSymbol




def courseField {β : ℝ} {s : Setup β} {m : Method s} (a : Course (Space Ω) m) (k : ℕ) (x : ℝ) :=
  arcPotential a.a (a.pre k) x

theorem read_field (u : SectionAt r) (z : Space Ω) (x : ℝ) :
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let y := m.tapeContact W φ q p r h ht hp hd u u.k
    y.field (m.data W φ p.i r u.k z) = courseField a u.k (-u.s) z := by
  intro a y
  let d := p.kinetic
  let e := Readout.reference p
  let hn := h.good.2.1.1
  have he : y.b.V (m.data W φ p.i r u.k z) = (a.pre u.k).V z := by
    change (m.startAt p.i r B p.c d e hn u.k u.k).V (m.data W φ p.i r u.k z) =
      (m.live W φ p.i r B p.c d e hn u.k).start.V z
    cases u.k with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ p.i r B p.c d e hn (k+1) z k (Nat.le_succ k) (fun _ => true)
  rw [← y.arc_field,arcPotential,he]
  rfl

theorem field_ident (u : SectionAt r) (x : ℝ) {Y : Type} [MeasurableSpace Y]
    (F : UnitTorusOperator → Y)
    (hF : ∀ {I : Type} [MeasurableSpace I] (U : I → UnitTorusOperator),
      (∀ f, Measurable (fun i => U i f)) → Measurable (F ∘ U)) :
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let b := m.physicalContact W φ q p r h u ht hp hd
    IdentDistrib (F ∘ b.field) (F ∘ courseField a u.k (-u.s))
      (Seed.product P : Measure (ℕ → Ω)) (supply P) := by
  intro a b
  let y := m.tapeContact W φ q p r h ht hp hd u u.k
  let T := m.data W φ p.i r u.k
  have hm := m.data_measurable W φ p.i r u.k
  have htape : IdentDistrib (T ∘ restore W) T (Seed.product P : Measure (ℕ → Ω)) (supply P) :=
    ⟨(hm.comp (restore_measurable W)).aemeasurable,hm.aemeasurable,m.restore_law W φ p.i r u.k⟩
  have hh : y.field ∘ T = courseField a u.k (-u.s) :=
    funext fun z => m.read_field W φ q p r h ht hp hd u z x
  have he : y.field ∘ (T ∘ restore W) = b.field := by
    rw [← Function.comp_assoc,hh]
    funext z
    rw [Function.comp_apply,← b.arc_field]
    rfl
  rw [← he,← hh,← Function.comp_assoc,← Function.comp_assoc]
  exact htape.comp (hF y.field y.field_meas)

end Critical.Shield.Method
