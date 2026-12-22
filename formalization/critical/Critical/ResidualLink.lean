import Critical.ResidualExact
import Critical.ResidualTape
import Critical.ContactQuarterLink
import Critical.ModulationBefore

/-! The exact field has a representation on the same prefix
as the free-noise polynomial, through the current mesh index. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance rsLinkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsLinkTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


open Alarm.Mass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Outer TwoLoop.Return
variable (u : SectionAt r)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

open Outer.Residual RealAxis.HeatSymbol

include h in
theorem current_padding (hj : u.k < r.k) :
    m.padding φ p.i r u.k ≤ m.separation φ (L+1) B * Real.sqrt (time u.s) := by
  have hv := m.separation_bound φ p.i r h.hl h.hb (le_refl 1) u.k hj
  rw [mul_one] at hv
  have he : r.t (u.k+1) ≤ 2^2*time u.s :=
    (r.drift _ hj).2.trans (mul_le_mul (by linarith only [q.setup.small]) u.before
      (r.pos _).le (by norm_num))
  have hh : Real.sqrt (r.t (u.k+1)) ≤ 2*Real.sqrt (time u.s) := by
    have h₁ := time_pos u.s
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,Real.sq_sqrt h₁.le]; exact he⟩
  have hu := hv.trans (mul_le_mul_of_nonneg_left hh (m.separation_pos φ _ _).le)
  linarith only [hu,m.cellRadius_pos r zero_lt_one u.k]

theorem current_exact (f g : H) (z : ℕ → Ω) :
    let y := m.tapeContact W φ q p r h ht hp hd u u.k
    let b := m.physicalContact W φ q p r h u ht hp hd
    exactPair b f g z = exactPair y f g (m.restoredTape W φ p.i r u.k z) := by
  intro y b
  let a := Readout.reference p
  let v := restore W z
  let t := m.data W φ p.i r u.k v
  have hh : y.b.V t = b.b.V z := by
    change (m.startAt p.i r B p.c p.kinetic a h.good.2.1.1 u.k u.k).V t =
      (m.reached W φ q p r h u.k).start.V z
    unfold t
    generalize u.k = j
    cases j with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ p.i r B p.c p.kinetic a h.good.2.1.1 (k+1)
        v k (Nat.le_succ k) (fun _ => true)
  change exactPair b f g z = exactPair y f g t
  rw [exactPair,exactPair,← b.field_eq,← y.field_eq,hh]
  rfl


end Critical.Shield.Method
