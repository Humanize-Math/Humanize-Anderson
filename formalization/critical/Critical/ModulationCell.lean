import Critical.ModulationSparse
import Critical.BornRare
import Critical.AlarmMassSupport

/-! Vanishing on a good cell is stable under modulation. This transfers
the rarity of an alarm to the first and second commutators as well. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modCellTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w : ℝ} {x : UnitTorus} {b : Seed.Cover w}

variable {F : Fin b.n → Set Ω} {R : ℝ}

structure CellAction (b : Seed.Cover w) (F : Fin b.n → Set Ω) (T : Ω → Op) : Prop where
  meas : ∀ u, Measurable (fun z => T z u)
  silent : ∀ z j, z ∉ Density.touched b F j → ∀ u, Inside u (b.center j) w → T z u = 0

theorem CellAction.next (h : CellAction b F X) :
    CellAction b F (fun z => bracket (shift k) (X z)) := by
  constructor
  · intro u
    exact (h.meas (shift k u)).sub ((shift k).continuous.measurable.comp (h.meas u))
  · intro z j hz u hu
    have hh : Inside (shift k u) (b.center j) w := by
      filter_upwards [hu,torusMultiplication_coe (phase k) u] with x hx he hf
      rw [shift,he,hx hf,mul_zero]
    rw [bracket,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,h.silent z j hz _ hh,h.silent z j hz _ hu,map_zero,sub_zero]

theorem CellAction.sparse (h : CellAction b F X) (hw : 0 < w) (hu : w ≤ 1) (hr : 0 ≤ R)
    (hf : ∀ j, MeasurableSet (F j)) (he : ∀ j, (P : Measure Ω).real (F j) ≤ R)
    (hb : ∀ z, ‖X z‖ ≤ B) (ha : 0 ≤ A) (hc : B^2*81*Real.sqrt R ≤ A^2) :
    Sparse P X A :=
  ⟨ha,_,_,Density.cell_small b F hw hu hr hf he B,
    Density.cell_bounds b (Density.touched b F) h.meas hb
      (fun z j hz f => h.silent z j hz _ (slice_inside b j f)),hc⟩

theorem CellAction.shifts (h : CellAction b F X) (hw : 0 < w) (hu : w ≤ 1) (hr : 0 ≤ R)
    (hf : ∀ j, MeasurableSet (F j)) (he : ∀ j, (P : Measure Ω).real (F j) ≤ R)
    (hb : ∀ z, SmoothAt (shift k) (X z) r B) (ha : 0 ≤ A) (hs : 0 ≤ r)
    (hc : B^2*81*Real.sqrt R ≤ A^2) :
    SparseShifts P (shift k) X r A := by
  refine ⟨h.sparse hw hu hr hf he (fun z => (hb z).zero) ha hc,
    (h.next k).sparse hw hu hr hf he (fun z => (hb z).one) (by positivity) ?_,
    ((h.next k).next k).sparse hw hu hr hf he (fun z => (hb z).two) (by positivity) ?_⟩
  · simpa only [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_left hc (sq_nonneg r)
  · simpa only [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_left hc (sq_nonneg (r^2))

end Critical.Trajectory.FirstContact.Outer.Modulation
