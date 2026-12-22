import Critical.AnnulusFrozenFoundation
import Critical.MaskCausal
import Critical.MaskAlarm

/-! Solving the causal equations gives all the amplitudes. The
principal part stays unchanged. The non-local part entering IMS is
the sum of the accumulated heat insertions and one screening term. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (a : RealAxis.HeatSymbol)

def rawRule (n : ℝ) : Rule (Space Ω) where
  m := m.rawAmplitude W r a n
  meas j b := (m.rawTest r a n j b).mask_measurable m.d _ _ (m.input_measurable W r n j)
  range j b := (m.rawTest r a n j b).mask_range m.d _ _

def rule (n : ℝ) : Rule (Space Ω) where
  m := m.amplitude W r a n
  meas := m.measurable W r a n
  range := m.range W r a n

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hn : 0 < n) (b : Sample (Space Ω))

theorem alarms (j : ℕ) (u : Fin (r.tiles j).n) :
    let f := m.rule W r a n
    (((f.paint r hn b).masks r).cell j).event u ⊆
      {ω | m.alarm r a n j (((f.flow r hn b).layer b j).start) ((r.tiles j).center u) ω} := by
  intro f ω hω
  obtain ⟨x,hx,h⟩ := ((f.paint r hn b).active_iff r j u ω).mp hω
  rw [f.equation] at h
  exact m.activated W r a j _ ω _ x (by rw [← hx]; exact (r.tiles j).near x) h

theorem geometry (fit : Fits s N n m.width.B)
    (hg : b.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b.V ω u)) (ω : Space Ω) :
    let a := matrixHeat G hG
    ((m.rule W r a n).flow r hn b).Geometry b ω a :=
  Frozen.Basic.geometry m r hG hn b (m.rule W r (matrixHeat G hG) n)
    (m.input W r n) (fun _ _ => rfl) fit hg hv ω

end Method
end Critical.Shield
