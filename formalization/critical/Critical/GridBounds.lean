import Critical.GridEstimates
import Critical.TransitFlatBoardTests

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance gridFamiliesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Bounds for the board at the fixed cutoff used by a level path. -/
def FixedGrid {α b β : ℝ} (p : Parameters α b β) (κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ n in atTop, ∃ᶠ R in atTop,
    Gauge.BoardTests W φ (p.heatCandidate φ W B l n) B R κ

/-- At varying cutoff it suffices to construct the estimates at arbitrarily
large comparison constants, with no choice of vector field yet. -/
def MovingGrid {α b β : ℝ} (p : Parameters α b β) : Prop :=
  ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ i in atTop, ∀ᶠ R in atTop,
    ∃ᶠ J in atTop, ∃ᶠ C in atTop, ∃ θ > (0:ℝ), θ ≤ 1/5000000000 ∧
    ∃ M > 0, ∃ c > 0, ∃ F ≥ 0, ∀ n : ℕ, 0 < n → ∃ r : ℕ, 2 ≤ θ*r ∧
    ∀ K₁ K₂ K₃ : ℝ, ∀ᶠ N in atTop,
      OuterSlotTests W φ (p.heatCandidate φ W B l i) B J R N C θ M p.tiny n r c F K₁ K₂ K₃

/-- The order of choices is fixed before the large clipping parameter
and before the observation windows. -/
def GridBounds : Prop :=
  ∃ κ > (0:ℝ), κ ≤ 1/1000000000 ∧
  ∃ᶠ β in 𝓝[>] (0:ℝ), ∀ p : Parameters (1/100000000) (1/100000000000) β,
    FixedGrid φ W p κ ∧ MovingGrid φ W p

variable {φ W}
theorem fixed_moving_grids {α b β κ : ℝ} {p : Parameters α b β}
    (hfix : FixedGrid φ W p κ) (hmov : MovingGrid φ W p) :
    GridEstimates φ W p κ := by
  obtain ⟨l⟩ := Alarm.Direct.exists_list
  filter_upwards [hfix,hmov] with B hf hm
  refine ⟨l,Filter.Eventually.frequently ?_⟩
  filter_upwards [hf l,hm l] with n hf hm
  exact (hf.and_eventually hm).mono fun _ h => ⟨h.1,h.2⟩

theorem GridBounds.family (h : GridBounds φ W) (hT : TalentiSharpSobolev4) :
    SlotFamily φ W := by
  obtain ⟨κ,hκ,hκ',hh⟩ := h
  have hp := parameters (by norm_num : (0:ℝ) < 1/100000000) (by norm_num)
    (by norm_num : (0:ℝ) < 1/100000000000) (by norm_num)
  have hs : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/8000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num))
  refine ⟨1/100000000,1/100000000000,1/1000,by norm_num [Critical.Budget.tau,Critical.Budget.a],
    le_rfl,κ,hκ,by linarith only [hκ'],(hh.and_eventually (hp.and hs)).mono ?_⟩
  rintro β ⟨hβ,p,hb⟩
  have hgrid := fixed_moving_grids (hβ p).1 (hβ p).2
  exact ⟨p,hgrid.slots hT (by linarith only [hb]) le_rfl hκ (by linarith only [hκ'])⟩

end Critical.Trajectory.Chart
