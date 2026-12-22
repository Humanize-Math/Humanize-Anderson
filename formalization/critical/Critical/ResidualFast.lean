import Critical.ResidualCut
import Critical.ContactQuarterMedium
import Critical.AlarmWeight

/-! A common off-diagonal estimate for arbitrary localized
inputs, on the full kinetic cube. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsFastFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsFastTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}

open Readout Decay

private theorem free_rate {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d) :
    ∃ κ : ℝ, 0 < κ ∧ 4*a*κ ≤ b ∧ (a*κ)^2*(6+d) ≤ 1/2 := by
  let c := b / (4*a+1)
  let e := Real.sqrt (1/(2*(a^2*(6+d)+1)))
  let κ := min c e
  have hc : 0 < c := by unfold c;positivity
  have he : 0 < e := by unfold e;positivity
  have hk : 0 < κ := lt_min hc he
  have h₀ : κ*(4*a+1) ≤ b := (le_div_iff₀ (by positivity)).mp (min_le_left c e)
  have hl := pow_le_pow_left₀ hk.le (min_le_right c e) 2
  rw [show e^2 = 1/(2*(a^2*(6+d)+1)) from Real.sq_sqrt (by positivity)] at hl
  have hm := (le_div_iff₀ (by positivity)).mp hl
  exact ⟨κ,hk,by linarith only [h₀,hk],by nlinarith only [hm,sq_nonneg κ]⟩

theorem rapid_free :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (y : Contact Ω δ), y.a = matrixHeat G hG → y.S=w^2 →
      Rapid (y.a.shortGreen y.s) w C κ := by
  obtain ⟨A,hA,hg⟩ := shell_gauge
  obtain ⟨b,M,hb,hM,he⟩ := matrix_cost
  obtain ⟨κ,hκ,h₁,h₂⟩ := free_rate hA hb hM
  refine ⟨fastCost 2 κ,κ/6,by unfold fastCost;positivity,by positivity,?_⟩
  intro w hw hu hπ G hG y hy ht
  have hs : y.a.shortGreen y.s = Mass.green (matrixHeat G hG) (w^2) := by
    rw [← ht,← hy,Mass.green,Contact.S,RealAxis.HeatSymbol.time,
      Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp,neg_neg]
  rw [hs]
  suffices hh : ∀ (x : UnitTorus) (R : ℝ) (u : H),
      ‖Decay.weight (Decay.shell x w κ R) (Mass.green (matrixHeat G hG) (w^2) u)‖ ≤
      2*w^2*‖Decay.weight (Decay.shell x w κ R) u‖ from by
    intro x f hf R
    exact rapid hw hu hκ.le (by norm_num) hh hf R
  intro x R u
  have hh : A*κ/w*w = A*κ := div_mul_cancel₀ _ hw.ne'
  exact Contact.free_weight hG (hg x hw hκ.le R) hw (he hG hw hu hπ)
    (by rw [mul_assoc (4:ℝ),hh,← mul_assoc];exact h₁) (by rw [hh];exact h₂) u

theorem rapid_actual (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (y : Contact Ω δ), y.a = matrixHeat G hG → y.S=w^2 →
      ∀ z, Prepared (y.b.V z) w B → Rapid (y.G z) w C κ := by
  obtain ⟨κ,hk,hh⟩ := matrix_transfer hd hb
  refine ⟨fastCost (2/δ) κ,κ/6,by unfold fastCost;positivity,by positivity,?_⟩
  intro w hw hu hπ G hG y hy ht z hz
  exact rapid hw hu hk.le (by positivity) (hh hw hu hπ hG (y.medium hG z hy ht) hz)

end Residual

end Critical.Trajectory.FirstContact.Outer
