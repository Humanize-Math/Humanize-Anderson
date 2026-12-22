import Critical.AnnulusRateCharge
import Critical.ResetChargeLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)

local notation "ν₁" => (volume : Measure UnitTorus)


def Rated (z : ℕ → Ω) (j : ℕ) (G : ℝ) : Prop :=
  ∀ l < j, ∀ x, |h.maskRate l z 0 (h.jet (uniformInput (-w.2.1.2.1)) s.surface l z) x|
    / s.grid.t (l+1) ≤ G

theorem uniform_limit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hp : m.Profiles) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ d : ℕ, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {k : ℕ}
      (h : s.Room w) (z : ℕ → Ω), k ≤ s.grid.k →
      Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A →
      h.Rated z k (Real.exp (η*A)*w.2.1.2.1) := by
  obtain ⟨d,hd⟩ := stationary_limit W φ m B hp n hη
  refine ⟨d,?_⟩
  filter_upwards [hd,eventually_ge_atTop (1:ℝ)] with A ha hu
  intro s w k h z hk hz l hl x
  let V (t : ℕ) := h.jet (uniformInput (-w.2.1.2.1)) s.surface t z
  have he : h.Follows z 0 V 0 k := by
    intro i _
    rw [← h.uniform_mask z (V i) (-w.2.1.2.1)]
    rfl
  have hg := (Real.exp_pos _).le.trans (h.annular_coupling hu)
  have h₀ : ‖V 0‖ ≤ w.2.1.2.1 := by
    unfold V
    rw [h.uniform_split]
    simp only [feedback,earlierJet,Finset.range_zero,Finset.sum_empty,add_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ hg ?_
    intro f
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg hg]
  exact (ha h z V hk he hz l hl x).trans (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le)

theorem feedback_local (z : ℕ → Ω) (u : UnitTorusL2)
    {G F : ℝ} {E : ℕ → Set (ℕ → Ω)} (hG : 0 ≤ G)
    (hc : h.Rated z j G) (hu : ‖u‖ ≤ 2/β)
    (he : ∀ l < j, z ∉ E l → ∀ᵐ x ∂ν₁,
      ‖Sync.heat (s.grid.pos (l+1)) s.rolling_good.2.1.1 u x‖ ≤ F) :
    |(⟪u,h.feedback j z u⟫_ℂ).re| ≤
      ∑ l ∈ Finset.range j, h.sliceBill (E l) F G l z := by
  rw [feedback,earlierJet,ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro l hl
  have h₁ := Finset.mem_range.mp hl
  rw [h.uniform_mask]
  exact h.sliceBill_bound z _ u hG (hc l h₁) hu (he l h₁)

end Room
end Gauge
end Critical.Shield.Method.Vary
