import Critical.ContactEighthPayment
import Critical.ContactEighthRange
import Critical.ContactEighthCost
import Critical.ContactEighthTail
import Critical.ContactBridgePath
import Critical.RecordShift

/-! A common near-diagonal probability estimate suffices on every
physical arc, with fixed heat parameter one eighth. -/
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



theorem physical_reduced {f z₁ a : ℝ} (hf : 0 < f) (hz : 0 < z₁) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let y := m.physicalContact W φ q p r h u ht hp hd
      OffBall.Source.SmallPoints (Seed.product P : Measure (ℕ → Ω)) y.field y.eighth
        (Real.sqrt y.S) N (roughThreshold f N 4) z₁ K a →
        y.ReducedPoint (Seed.product P) (le_refl (1/4:ℝ)) p.g := by
  obtain ⟨C,b,hC,hb,hk⟩ := Contact.eighth_range (Ω := ℕ → Ω) q.setup.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨1/b,by positivity,?_⟩
  filter_upwards [small_sections q.setup.beta,OffBall.Source.threshold_moment hf ha hC,
    (tendsto_roughThreshold_atTop_zero f 4).eventually (ge_mem_nhds hz),
    eventually_ge_atTop (1:ℝ)] with N hu hn hz' hN
  intro p r h ht hp hd u y hs
  have hG := matrixCube_of_upper p.symm p.cube
  have hh : 0 < micro (L+1) B p.i := (r.pos 0).trans_eq r.start
  have hw := Real.sqrt_pos.mpr y.positive
  obtain ⟨hu',hπ⟩ := hu y.S u.short
  refine y.eighth_payment hG rfl (Seed.product P) (div_nonneg q.setup.bound hh.le)
    (fun z => Alarm.physical_bound W φ m hG h.good.2.1.1 r ht h hp
      (point_mass p.size.length p.mass) 0 (restore W z) u.k u.stop) ?_
  intro x v
  exact (OffBall.Source.near_moment hw hC hb (OffBall.Source.threshold hf hN) hz'
    y.field_meas (fun z => hk hw hu' hπ hG y rfl (Real.sq_sqrt y.positive.le).symm z
      (m.prepared_contact W φ q p r h ht hp hd u z)) hs x v).trans
    (hn p.g_positive p.coupling_scale)

end Critical.Shield.Method
