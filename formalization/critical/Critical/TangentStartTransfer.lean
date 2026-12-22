import Critical.TangentStartTail

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartTransferTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Shield.Alarm Decay Residual
variable {w κ δ : ℝ}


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


theorem free_tail :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (y : Contact Ω δ), y.a = matrixHeat G hG → y.S=w^2 →
      ∀ x L, ‖free y x - cut x (L*w) (free y x)‖ ≤ C*Real.exp (-(κ*L)) := by
  obtain ⟨A,hA,hg⟩ := shell_gauge
  obtain ⟨b,M,hb,hM,he⟩ := matrix_cost
  obtain ⟨κ,hκ,h₁,h₂⟩ := free_rate hA hb hM
  obtain ⟨C,hC,hh⟩ := shrink (Ω := Ω) (δ := δ) hκ (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨C,κ/6,hC,by positivity,?_⟩
  intro w hw hu hπ G hG y hy ht
  refine hh hw hu y ht (y.a.shortGreen y.s) ?_
  rw [← Shield.Spatial.green_eq,ht,hy]
  intro x R u
  have hh : A*κ/w*w = A*κ := div_mul_cancel₀ _ hw.ne'
  exact Contact.free_weight hG (hg x hw hκ.le R) hw (he hG hw hu hπ)
    (by rw [mul_assoc (4:ℝ),hh,← mul_assoc];exact h₁) (by rw [hh];exact h₂) u

def resolved (y : Contact Ω δ) (x : UnitTorus) (z : Ω) := y.G z (input y x)

theorem resolved_tail (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (y : Contact Ω δ), y.a = matrixHeat G hG → y.S=w^2 →
      ∀ z, Prepared (y.b.V z) w B →
      ∀ x L, ‖resolved y x z - cut x (L*w) (resolved y x z)‖ ≤
        C*Real.exp (-(κ*L)) := by
  obtain ⟨κ,hk,hh⟩ := matrix_transfer hd hb
  obtain ⟨C,hC,h⟩ := shrink (Ω := Ω) (δ := δ) hk (show (0:ℝ) ≤ 2/δ by positivity)
  refine ⟨C,κ/6,hC,by positivity,?_⟩
  intro w hw hu hπ G hG y hy ht z hz
  exact h hw hu y ht (y.G z) (hh hw hu hπ hG (y.medium hG z hy ht) hz)

end Critical.Trajectory.FirstContact.Outer.Start
