import Critical.TangentFlowPieces
import Critical.TangentFlowDensityPair


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowMonotoneFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {s D C g H R : ℝ} {S : Slot Ω → Prop} {V : Channels Ω} {f : I → ℝ}

theorem Density.mono (h : Density s D f) (he : D ≤ C) : Density s C f := by
  obtain ⟨ρ,hi,hb,hf⟩ := h
  exact ⟨ρ,hi,hb.trans he,hf⟩

theorem PairMeasure.mono (h : PairMeasure μ a t V D) (he : D ≤ C) :
    PairMeasure μ a t V C := by
  obtain ⟨ρ,hi,hb,hf⟩ := h.double
  exact ⟨h.positive.trans he,h.single.mono he,ρ,hi,hb.trans
    (mul_le_mul_of_nonneg_left he (pos _).le),hf⟩

theorem Pieces.mono (h : Pieces μ S s D g H R) (he : D ≤ C) :
    Pieces μ S s C g H R := by
  have hd := h.constant
  have hg := h.coupling
  have hh := h.tangent
  have hw := h.weight
  have hs := h.positive
  refine ⟨hs,hd.trans he,hg,hh,hw,
    fun x hx => (h.first x hx).trans ?_,
    fun x hx => (h.first' x hx).trans ?_,
    fun x y hx hy => (h.second x y hx hy).trans ?_,
    fun x y hx hy => (h.second' x y hx hy).trans ?_,
    fun x y z hx hy hz => (h.third x y z hx hy hz).trans ?_,
    fun x y z hx hy hz => (h.third' x y z hx hy hz).trans ?_,
    fun x y z w hx hy hz hw => (h.fourth' x y z w hx hy hz hw).trans ?_⟩
  all_goals gcongr

theorem Entries.mono (h : Entries μ V s D g H) (he : D ≤ C) :
    Entries μ V s C g H :=
  fun k l => (h k l).mono he

end Critical.Tangent.Cubic
