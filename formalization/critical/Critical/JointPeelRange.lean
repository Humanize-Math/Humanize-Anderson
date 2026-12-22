import Critical.ContactSurveyPeel
import Critical.ContactSurveyEstimates
import Critical.ContactQuarterTape

/-! Deterministic off-diagonal bounds for every arc of an admissible
record, including the final post-insertion section. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace AdmissibleRecord

theorem course_kernel (q : Plan β) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {m : Method q.setup} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j →
      Real.exp x ≤ 1 ∧ (∀ f, Measurable fun z => courseField a j x z f) ∧
      ∀ {t : ℝ} (ht : 0 < t), t = α*(Real.exp x)^2 →
      ∀ z, KernelCost ht (Real.exp x) C γ (courseField a j x z) := by
  obtain ⟨C,γ,hc,hγ,h⟩ := Mass.kernel_exponential hα q.setup.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨C,γ,hc,hγ,?_⟩
  filter_upwards [small_sections q.setup.beta] with N hN
  intro m a ha he j hj x hx
  obtain ⟨M,p,r,d,ht,hp,hd,_,_,_,he⟩ := he
  let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  have hj' : j ≤ r.k := by rw [he] at hj; exact hj
  have hx' : x ∈ r.arc j := by rw [he] at hx; exact hx
  have hM : M = N := by
    rw [← ha,he]
    exact p.size.length.symm
  let u := r.onArc hj' hx'
  let y := m.tapeContact W φ q p r d ht hp hd u j
  let T := m.data W φ p.i r j
  have hh : y.field ∘ T = courseField a j x := by
    subst a
    have h₀ := funext fun z => m.read_field W φ q p r d ht hp hd u z ξ
    change y.field ∘ T = courseField _ j (- -x) at h₀
    rw [neg_neg] at h₀
    exact h₀
  have hS : y.S = (Real.exp x)^2 := by
    change (Real.exp (- -x))^2 = _
    rw [neg_neg]
  have hw := Real.exp_pos x
  have hs : Real.sqrt y.S = Real.exp x := by rw [hS,Real.sqrt_sq hw.le]
  have h₀ : y.S ≤ Real.exp (-2*β*N) := by rw [← hM]; exact u.short
  obtain ⟨hu,hπ⟩ := hN _ h₀
  rw [hs] at hu hπ
  rw [← hh]
  refine ⟨hu, fun f => (y.field_meas f).comp (m.data_measurable W φ p.i r j),?_⟩
  intro t htime H z v v'
  have htime' : 4*t ≤ 1 := by
    rw [H]
    have h₁ := mul_le_mul hα' (pow_le_one₀ hw.le hu (n := 2)) (sq_nonneg _) (by norm_num)
    linarith only [h₁]
  let hG := matrixCube_of_upper p.symm p.cube
  let b := y.medium hG (T z) rfl hS
  have hprep : Decay.Prepared (y.b.V (T z)) (Real.exp x) heatCost := by
    rw [← hs]
    exact m.prepared_tape W φ q p r d ht hp hd u j (T z)
  have he := h hw hu hπ htime H htime' hG b hprep v v'
  change (Real.exp x)^6*‖physicalHeatSmoothedKernel htime b.effective (v,v')‖ ≤ _
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (Real.exp x)^6)).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 6 hw.ne')]
  rfl

end AdmissibleRecord
end Critical.Shield.Method
