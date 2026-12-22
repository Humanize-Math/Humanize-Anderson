import Critical.ScoreOrdinary
import Critical.ContactSurveyReading

/-! A test heated at an older cut changes little in a finer quadratic
form. The factor in front of this form is the finer time, so that the
bound is uniform even at very small cut radii. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000
open ProbabilityTheory Method OffBall.Source Mass
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {α : ℝ}

  {T f z₁ c M : ℝ} {a : ∀ n, Scan.Base (v n)}


def fee (q : Seed.Plan β) (α : ℝ) :=
  (Medium.ceiling α (10*q.setup.δ)+1)*(2*(1+α⁻¹)+1)

theorem fee_nonneg (q : Seed.Plan β) (ha : 0 < α) : 0 ≤ fee q α := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have h := Medium.ceiling_nonneg ha hd
  unfold fee
  positivity

theorem form_bound (h : b.p.Origin W φ L B) (ht : b.time ≤ 1) (ha : 0 < α)
    (j : ℕ) (z : Space Ω) (u v : UnitTorusL2) :
    |b.stamp j * (⟪b.heatAt j ha u,b.effAt j z (b.heatAt j ha v)⟫_ℂ).re| ≤
      fee q α*‖u‖*‖v‖ := by
  let x := Classical.choice (track h z)
  obtain ⟨G,hG,hk,_⟩ := h.reference (b.j-j)
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have h₀ := (x.medium j).tested_norm hG (hk.trans (matrixKinetic_eq_heat hG))
    hd ha ((x.prior j).trans ht) v
  rw [x.heatAt j ha,Visit.effAt,b.inverseAt_eq j (x.stamp j) (x.medium j).step,
    ← x.stamp,terminalSmoothing_inner_symmetric,← real_pair,abs_mul,
    abs_of_pos (x.medium j).step.pos]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (x.medium j).step.pos.le).trans ?_
  rw [←mul_assoc,mul_comm _ ‖u‖,mul_assoc ‖u‖,mul_comm (fee q α),mul_assoc ‖u‖ (fee q α)]
  exact mul_le_mul_of_nonneg_left h₀ (norm_nonneg u)

theorem stamp_order {i j : ℕ} (hij : i ≤ j) :
    b.stamp j ≤ b.stamp i :=
  b.p.r.increasing (Nat.succ_le_succ (Nat.sub_le_sub_left hij _))
    (Nat.succ_le_succ (Nat.sub_le _ _) |>.trans b.inside)

theorem heated (ha : 0 < α) {i j : ℕ} (hij : i ≤ j) (u : UnitTorusDomain) :
    ∃ r : UnitTorusL2, b.heatAt i ha u = b.heatAt j ha r ∧ ‖r‖ ≤ ‖(u:UnitTorusL2)‖ ∧
      ‖r-(u:UnitTorusL2)‖ ≤ α*b.stamp i*‖bareDomainOperator 1 u‖ := by
  let d := α*(b.stamp i-b.stamp j)
  have hd : 0 ≤ d := mul_nonneg ha.le (sub_nonneg.mpr (stamp_order hij))
  let T := terminalSmoothing d 1 hd zero_lt_one
  refine ⟨T u,?_,(T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (show ‖T‖ ≤ 1 from torusFourierMultiplier_norm_le _ _ _)),?_⟩
  · apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold Visit.heatAt T
    rw [terminalSmoothing_repr,terminalSmoothing_repr,terminalSmoothing_repr,
      ← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
    congr 4
    unfold d
    ring
  · refine (smooth_loss hd zero_lt_one u).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (b.stamp_pos j).le) ha.le

def value (ha : 0 < α) (b : Visit (law P : Measure (Space Ω)) scope) (i j : ℕ)
    (k : RareWeakPDETest) := Scan.sample ha b i k.asLp k.asLp (b.effAt j)

theorem delay (h : b.p.Origin W φ L B) (ht : b.time ≤ 1) (ha : 0 < α)
    {i j : ℕ} (hij : i ≤ j) (k : RareWeakPDETest) (z : Space Ω)
    (u : UnitTorusDomain) (hu : (u:UnitTorusL2) = (b.site.window z).view.adjoint k.asLp)
    (he : b.time * ‖bareDomainOperator 1 u‖ ≤ TestingScale.energy k) :
    |b.stamp j / b.time * (value ha b i j k z - value ha b j j k z)| ≤
      2 * fee q α * ‖k.asLp‖ * α * TestingScale.energy k * (b.stamp i / b.time) := by
  have hb : 0 < b.time := b.p.r.pos _
  have hn : ‖(u:UnitTorusL2)‖ ≤ ‖k.asLp‖ :=
    (congrArg norm hu).le.trans ((b.site.window z).lift_norm k.asLp)
  obtain ⟨r,hr,h₀,h₁⟩ := heated (b := b) ha hij u
  let v := (u : UnitTorusL2)
  have hf := fee_nonneg q ha
  have hd := form_bound h ht ha j z
  have h₂ := (hd (r-v) r).trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hf)
    (h₀.trans hn) (norm_nonneg _) (by have := b.stamp_pos i; positivity))
  have h₃ := (hd v (r-v)).trans (mul_le_mul (mul_le_mul_of_nonneg_left hn hf)
    h₁ (norm_nonneg _) (by positivity))
  simp only [map_sub,inner_sub_left,inner_sub_right,Complex.sub_re] at h₂ h₃
  simp only [value,Scan.sample,Flux.input,← hu,hr,Flux.pair_apply]
  rw [← mul_sub,←mul_assoc,div_mul_cancel₀ _ hb.ne']
  refine le_trans ?_ (show 2 * fee q α * ‖k.asLp‖ * α * (b.time * ‖bareDomainOperator 1 u‖) *
    (b.stamp i / b.time) ≤ _ from mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by positivity)) (div_nonneg (b.stamp_pos i).le hb.le))
  rw [show 2 * fee q α * ‖k.asLp‖ * α * (b.time * ‖bareDomainOperator 1 u‖) *
      (b.stamp i / b.time) = 2 * fee q α * ‖k.asLp‖ * (α*b.stamp i*‖bareDomainOperator 1 u‖) by
        field_simp; ring]
  simp only [v] at h₂ h₃
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₂,abs_le.mp h₃]

end Critical.Shield.Alarm.Selection

