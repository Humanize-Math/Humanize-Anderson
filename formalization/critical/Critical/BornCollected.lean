import Critical.BornSplit
import Critical.BornClampPrice

/-! The contribution of the complete mask history, with its finite
cutoff and all constants visible. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance bornCollectedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance bornCollectedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


def clippingCost (φ : UnitTorusMollifier) (B : ℝ) :=
  Density.clipPrice B φ.exists_initialNoiseTest_scale.choose

theorem inserted_error {x : ℝ} (hx : |x| ≤ 2*β/1000)
    (hs : 1 + Real.log (8*(L+1+B+1))/2 ≤ β*N/20)
    (hr : ∀ j < u.k, m.prefixAlarm W φ q p r x h.good.2.1.1 j)
    (hi : p.i.ε * (2*(φ.radius+3)) < 1)
    (hu : p.i.ε^2 ≤ RealAxis.HeatSymbol.time u.s)
    (ha : amplitudeSq p.i (RealAxis.HeatSymbol.time u.s) p.g ≤ 1) :
    let y := m.physicalContact W φ q p r h u ht hp hd
    let A := amplitudeSq p.i y.S p.g
    let C := 2+6*energyPrice φ
    Stay.Second π₀ (insertionWave φ (Seed.copy W 0) p.i y p.g p.c)
      (2*(C*(clippingCost φ B*A^6)) + 2*((u.k:ℝ)^2*(C*layerCost (B := B) q p y.S))) := by
  intro y A C
  let V := Seed.copy W 0
  let X := m.appliedClip W φ q p r h ht hp hd u
  let Y := m.appliedLayer W φ q p r h ht hp hd u
  have hc : p.i.ε * φ.radius < 1/2 := by linarith only [hi,p.i.positive]
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ p.i.positive hi
  have hb : Measurable X ∧ Stay.Second π₀ X (C*(clippingCost φ B*A^6)) :=
    priced_test φ V p.i y p.g (matrixCube_of_upper p.symm p.cube) rfl hc ha
      ⟨_,Density.clip_small φ V p.i h.hb hu hD,Density.clip_bounds φ V p.i B y.S⟩
  have hl (j) (hj : j < u.k) :
      Measurable (Y j) ∧ Stay.Second π₀ (Y j) (C*layerCost (B := B) q p y.S) := by
    refine m.layer_test W φ q p r h ht hp hd u hj hc ha (fun k => (hr j hj k).trans ?_)
    exact deviation_small r j (hj.trans_le u.stop) h.hl h.hb
      (by rw [p.size.length]; linarith only [p.i.length_pos,p.size.length]) hs hx
  let Z := fun z => ∑ j ∈ Finset.range u.k, Y j z
  have hz : Measurable Z :=
    Finset.measurable_sum _ fun j hj => (hl j (Finset.mem_range.mp hj)).1
  have hh := second_sum (k := u.k) (X := Y) (fun j hj => (hl j hj).1)
    (fun j hj => (hl j hj).2)
  have he : insertionWave φ V p.i y p.g p.c = fun z => X z - Z z :=
    funext (m.split_insertions W φ q p r h ht hp hd u)
  rw [he]
  refine hb.2.combine hh (by norm_num) (by norm_num) (hb.1.sub hz) ?_
  filter_upwards with z
  change ‖X z - Z z‖^2 ≤ 2*‖X z‖^2 + 2*‖Z z‖^2
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by linarith only [sq_nonneg (‖X z‖ - ‖Z z‖)])

end Critical.Shield.Method
