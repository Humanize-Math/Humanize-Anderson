import FixedMass.QuadraticTightnessNoiseHeat
import Critical.BornFourth
import Critical.TangentStartJet

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartCoupleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartCoupleTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

local instance ovCoupleVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

/-- Two real white-noise tests representing a prescribed complex statistic and its
    deterministic test vector, on the same underlying noise. -/
def Couples (X : Ω → ℂ) (f : H) : Prop :=
  ∃ v w : RealTorusL2, X =ᵐ[μ] mixed W v w ∧
    ∀ᵐ x ∂ν, f x = (v x : ℂ) + Complex.I * (w x : ℂ)

theorem mode_couples (k : I) :
    Couples W (ξ φ W i k)
      (transform φ (i.ε • periodicFrequency 1 k) • torusOperatorMode 1 (-k)) := by
  refine ⟨_,_,(mode_eq W φ i k).symm,?_⟩
  filter_upwards [averaged_apply φ k i.positive false,averaged_apply φ k i.positive true,
    Lp.coeFn_smul (transform φ (i.ε • periodicFrequency 1 k)) (torusOperatorMode 1 (-k)),
    torusOperatorMode_coe (L := 1) (-k)] with x ha hb hf hx
  rw [ha,hb,hf,Pi.smul_apply,hx,smul_eq_mul]
  simp only [modeComponentValue,Bool.false_eq_true,if_false,if_true]
  rw [mul_comm Complex.I,Complex.re_add_im,responseAt,zero_sub,mul_comm]

variable {W}
namespace Couples

theorem zero : Couples W (fun _ => 0) 0 := by
  refine ⟨0,0,?_,?_⟩
  · filter_upwards [whiteNoise_ae_evaluate_real_smul W 0 0] with z hz
    simp at hz
    simp [mixed,mix,lift,← hz]
  · filter_upwards [Lp.coeFn_zero ℂ 2 ν,Lp.coeFn_zero ℝ 2 ν] with x hx hy
    simp [hx,hy]

theorem add (h : Couples W X f) (k : Couples W Y g) :
    Couples W (fun z => X z+Y z) (f+g) := by
  obtain ⟨a,b,ha,hf⟩ := h
  obtain ⟨c,d,hc,hg⟩ := k
  refine ⟨a+c,b+d,?_,?_⟩
  · filter_upwards [ha,hc,whiteNoise_ae_evaluate_add W a c,whiteNoise_ae_evaluate_add W b d]
      with z he hf' hr hi
    rw [he,hf']
    simp only [mixed,mix,lift,← hr,← hi,Complex.ofReal_add]
    ring
  · filter_upwards [hf,hg,Lp.coeFn_add f g,Lp.coeFn_add a c,Lp.coeFn_add b d] with x h₁ h₂ h₃ h₄ h₅
    rw [h₃,h₄,h₅,Pi.add_apply,Pi.add_apply,Pi.add_apply,h₁,h₂]
    push_cast
    ring

theorem mul (h : Couples W X f) (c : ℂ) :
    Couples W (fun z => c*X z) (c • f) := by
  obtain ⟨a,b,ha,hf⟩ := h
  refine ⟨c.re • a + (-c.im) • b,c.im • a + c.re • b,?_,?_⟩
  · filter_upwards [ha,
      whiteNoise_ae_evaluate_add W (c.re • a) ((-c.im) • b),
      whiteNoise_ae_evaluate_add W (c.im • a) (c.re • b),
      whiteNoise_ae_evaluate_real_smul W c.re a,whiteNoise_ae_evaluate_real_smul W (-c.im) b,
      whiteNoise_ae_evaluate_real_smul W c.im a,whiteNoise_ae_evaluate_real_smul W c.re b]
      with z he hr hi h₁ h₂ h₃ h₄
    rw [he]
    simp only [mixed,mix,lift,← hr,← hi,← h₁,← h₂,← h₃,← h₄]
    apply Complex.ext <;> simp <;> ring
  · filter_upwards [hf,Lp.coeFn_smul c f,Lp.coeFn_add (c.re • a) ((-c.im) • b),
      Lp.coeFn_add (c.im • a) (c.re • b),Lp.coeFn_smul c.re a,Lp.coeFn_smul (-c.im) b,
      Lp.coeFn_smul c.im a,Lp.coeFn_smul c.re b] with x hx he hr hi h₁ h₂ h₃ h₄
    simp only [he,hr,hi,Pi.smul_apply,Pi.add_apply,h₁,h₂,h₃,h₄,hx,smul_eq_mul]
    apply Complex.ext <;> simp <;> ring

theorem sum {ι : Type*} (s : Finset ι) {U : ι → Ω → ℂ} {F : ι → H}
    (h : ∀ j, Couples W (U j) (F j)) :
    Couples W (fun z => ∑ j ∈ s, U j z) (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (W := W))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

end Couples

end Critical.Trajectory.FirstContact.Outer.Start
