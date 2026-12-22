import Critical.CapReady
import Critical.CapInterior
import Critical.CapWidth

/-!
For bounded displacements, no assumption that the shifted terminal
mass lies inside the microscopic interval is needed. The margin for
the midpoint is supplied by its actual initial mean and the interval
then absorbs the whole bounded family of displacements.
-/
noncomputable section
namespace Critical.Trajectory.Plan
open PAM4D FixedMass MeasureTheory Filter Topology Set Shooting
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} {p : Plan} {b : MassBox φ}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)} {i : Cutoff}

theorem History.starting {x : ℝ} (h : p.History b W i) (hs : p.Safe x) :
    |b.value W i x| < 5*b.B := by
  have he := (h.stay hs).2 _ h.initial.start.1
  rw [h.entrance x hs.1,h.variance x hs.1,h.cap,abs_mul,abs_of_pos i.variance_pos,
    mul_comm i.variance] at he
  exact lt_of_mul_lt_mul_right he i.variance_pos.le

theorem corridor {u : ℝ} (b : MassBox φ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (R : ℝ) :
    ∀ᶠ i in Cutoff.approach u, ∀ p : Plan, p.History b W i → p.Safe p.base →
      ∀ a : ℝ, |a| ≤ R → p.base + i.width*a ∈ Ioo p.I.1 p.I.2 := by
  obtain ⟨c,hc,hi⟩ := b.interior_quantitative (u := u) W
  filter_upwards [hi,b.displace (u := u) hc.2 R] with i h₁ h₂
  intro p h hs a ha
  have hb : p.base ∈ Icc (b.ends i).1 (b.ends i).2 := by
    rw [← h.box]
    exact hs.1
  have hd := abs_lt.mp (h₂ p.base (h₁ p.base hb (h.starting hs)) a ha)
  rw [h.box]
  change 1-b.offset i < p.base+i.width*a ∧ p.base+i.width*a < 1+b.offset i
  constructor <;> linarith only [hd.1,hd.2]

end Critical.Trajectory.Plan
