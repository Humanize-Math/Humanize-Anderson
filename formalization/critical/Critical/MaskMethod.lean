import Critical.AnnulusFrozenChoice
import Critical.MaskScores
import Critical.MaskFits
import Critical.MaskAuxMesh
import Critical.MaskSymbol

/-! Fix all deterministic test parameters before seeing any noise.
One IMS width suffices simultaneously for all kinetic matrices in the
chart. The independent random input at index j+1 is used only at j. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

structure Control {β : ℝ} (s : Setup β) where
  D : ℝ
  moment : ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {t : ℝ},
    0 < t → t ≤ 1 → HasMoment (Screen.corr (matrixHeat G hG) t) D
  width : Width (10*s.δ) (1+D)

theorem control {β : ℝ} (s : Setup β) : Nonempty (Control s) := by
  obtain ⟨D,hD,h⟩ := corr_moment
  obtain ⟨v⟩ := Width.exists (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)
    (add_nonneg zero_le_one hD)
  exact ⟨⟨D,h,v⟩⟩

structure Method {β : ℝ} (s : Setup β) extends Control s where
  d : Density
  probes : ℝ → Probes
  C : ℝ
  size : 0 < C
  H : ℝ
  pos : 0 < H

abbrev Space (Ω : Type) := (ℕ → Ω) × ℝ

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (a : RealAxis.HeatSymbol)

def input (n : ℝ) (j : ℕ) (ω : Space Ω) :=
  aux m.d.φ W j n (Real.sqrt (r.t (j+1))) ω.1

theorem input_measurable (n : ℝ) (j : ℕ) :
    Measurable (m.input W r n j) :=
  (aux_measurable m.d.φ W j n (Real.sqrt (r.t (j+1)))).comp measurable_fst

def rawTest {Z : Type} [MeasurableSpace Z] (n : ℝ) (j : ℕ) (b : Sample Z) :=
  let w := Real.sqrt (r.t (j+1))
  (m.probes w).choice b a (r.pos (j+1)) (m.width.B*w) (m.C*n*w) m.H (10*s.δ)

/-- Physical frequencies continue to parameterize the measurements.
Only the decision reference is selected from them. -/
def sensorRef (s : Setup β) (a : RealAxis.HeatSymbol) :=
  Frozen.pick (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) s.small a

def test {Z : Type} [MeasurableSpace Z] (n : ℝ) (j : ℕ) (b : Sample Z) :=
  let w := Real.sqrt (r.t (j+1))
  Frozen.guarded (m.probes w) b a (sensorRef s a) (r.pos (j+1))
    (m.width.B*w) (m.C*n*w) m.H (10*s.δ)

theorem test_on_gap {Z : Type} [MeasurableSpace Z] (n : ℝ) (j : ℕ) (b : Sample Z) (z : Z)
    (hg : Screen.Lower a (Screen.form (b.A z)) (r.t (j+1)) (10*s.δ)) :
    (m.test r a n j b).F z = (m.rawTest r (sensorRef s a) n j b).F z :=
  Frozen.guarded_eq _ _ (r.pos _) _ _ _ (Frozen.above (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) s.small a)
    (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) z hg

theorem test_of_eq {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    (n : ℝ) (j : ℕ) {b : Sample Z} {d : Sample Y} {z : Z} {u : Y}
    (he : b.A z = d.A u) :
    (m.test r a n j b).F z = (m.test r a n j d).F u := by
  funext y
  simp only [test,Frozen.guarded,Probes.run,he]

def rawAmplitude (n : ℝ) (j : ℕ) (b : Sample (Space Ω)) :=
  (m.rawTest r a n j b).mask m.d (Real.sqrt_pos.mpr (r.pos (j+1))) (m.input W r n j)

def amplitude (n : ℝ) (j : ℕ) (b : Sample (Space Ω)) :=
  (m.test r a n j b).mask m.d (Real.sqrt_pos.mpr (r.pos (j+1))) (m.input W r n j)

theorem measurable (n : ℝ) (j : ℕ) (b : Sample (Space Ω)) :
    Measurable (m.amplitude W r a n j b) :=
  (m.test r a n j b).mask_measurable m.d _ _ (m.input_measurable W r n j)

theorem range (n : ℝ) (j : ℕ) (b : Sample (Space Ω)) (ω : Space Ω) (z : UnitTorus) :
    m.amplitude W r a n j b ω z ∈ Set.Icc (0:ℝ) 1 :=
  (m.test r a n j b).mask_range m.d _ _ ω z

end Method
end Critical.Shield
