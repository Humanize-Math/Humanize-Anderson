import PaperAlignment.VaryEndpointMeter
import PaperAlignment.WaveInteriorEntries

/-! Readouts on arbitrary admissible dyadic records, without a scalar
terminal chart. The mesh is the one used by the original moving matrix. -/
noncomputable section
namespace Critical.Trajectory.Chart.MatrixMeter
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

open Method Method.MeanPath Method.Vary Method.Vary.MatrixStart Waves
open Reset Reset.Comparison
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {α u : ℝ} {j : ℕ} (a : MatrixMeter φ W α j)
variable {k : ℕ} {p : Record.Point (scale k) 2}

abbrev Point (k : ℕ) (p : Record.Point (scale k) 2) :=
  (dyadicArray α (fun _ => Record.Box.origin)).Interior φ W a.d a.s a.m a.B a.J a.A k p

open TwoLoop.Physical
def nativeField (w : a.Point k p) :=
  courseField (Tilt.course W φ a.m p w.r w.h p.c) w.w.k (-w.w.s)

def nativeVariance (w : a.Point k p) :=
  ProbabilityTheory.variance (Alarm.Kernel.constant (a.nativeField w)) (supply P)

def nativeTensor (w : a.Point k p) :=
  p.G + TwoLoop.Physical.matrix
    (fun l => ∫ ω, TwoLoop.Physical.obs l (a.nativeField w ω) ∂supply P)

theorem native_clock (w : a.Point k p) :
    physicalClock P p.G (Tilt.course W φ a.m p w.r w.h p.c) w.w.k (-w.w.s) =
    centerClock (a.nativeTensor w) (a.nativeVariance w) := by
  exact WaveRow.clock_normalization (Real.sqrt (a.nativeTensor w).det) (a.nativeVariance w)

def Active (w : a.Point k p) : Prop :=
  w.w.k < w.r.k ∧ -w.w.s ∈ w.r.arc w.w.k

private theorem native_entry {f : PAM4D.Grid 4 → ℝ}
    (h : ∀ i l, |TwoLoop.Physical.diff f i l| ≤ 1/256) (i l : Fin 4) :
    |TwoLoop.Physical.matrix f i l| ≤ 1/128 := by
  have h₀ := h i l
  have h₁ := h i i
  have h₂ := h l l
  simp only [TwoLoop.Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract]
  split
  · linarith only [h₁]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂]

theorem native_tensor [StandardBorelSpace Ω] [Nonempty Ω] :
    ∀ᶠ k in atTop, ∀ {p : Record.Point (scale k) 2}, ∀ w : a.Point k p,
      a.Active w → Modes.matrixCube (a.nativeTensor w) (1/64) := by
  obtain ⟨_,_,_,hd⟩ := a.survey
  filter_upwards [scale_tendsto.eventually (Half.wave_modes hd a.g),
    scale_tendsto.eventually (eventually_ge_atTop (16384:ℝ))] with k hk hn
  intro p w ha i l
  have hx := ha.2
  rw [w.hw] at hx
  have he := hk _ p.size.length w.band _ ha.1 hx
  have hu : |(a.nativeTensor w) i l - p.G i l| ≤ 1/128 := by
    rw [nativeTensor,Matrix.add_apply,add_sub_cancel_left,nativeField,w.hw]
    exact native_entry he i l
  have hc : 1/Real.sqrt (scale k) ≤ 1/128 :=
    one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le (by linarith only [hn]))
  exact (abs_sub_le _ (p.G i l) _).trans
    ((add_le_add hu ((w.cube i l).trans hc)).trans (by norm_num))

theorem interior_field (w : a.Point k p) :
    (recordContact W φ a.m p w.r w.h w.ht w.hp w.hd w.w).field = a.nativeField w := by
  let y := recordContact W φ a.m p w.r w.h w.ht w.hp w.hd w.w
  change y.field = arcPotential y.a y.b (-y.s)
  exact (funext y.arc_field).symm

theorem interior_entries [StandardBorelSpace Ω] [Nonempty Ω] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ {p : Record.Point (scale k) 2},
      ∀ w : a.Point k p, a.Active w →
      PointCut.Entry (supply P) (a.nativeField w) (-w.w.s) (scale k) C := by
  obtain ⟨_,_,_,hd⟩ := a.survey
  obtain ⟨C,hC,hh⟩ := PointCut.survey_entries hd
  refine ⟨C,hC,?_⟩
  filter_upwards [scale_tendsto.eventually hh] with k hk p w hw
  exact hk p.size.length p.size.length w.band hw.1 hw.2

end Critical.Trajectory.Chart.MatrixMeter
