import PaperAlignment.VaryEndpointMicro
import PaperAlignment.VaryEndpointSafe

/-! The two signs of the initial kinetic-matrix shooting experiment.
The cutoff and the coupling have their actual moving values. -/
noncomputable section
namespace Critical.VaryEndpoint.Micro
open PAM4D FixedMass MeasureTheory Modes Filter Topology Shield.Alarm.Mass
open scoped FixedMass
local instance endpointFacesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

theorem norm_green (a : RealAxis.HeatSymbol) {t : ℝ} (ht : 0 < t) :
    ‖green a t‖ ≤ t := by
  unfold Shield.Alarm.Mass.green RealAxis.HeatSymbol.shortGreen
  refine (torusFourierMultiplier_norm_le _ _ _).trans_eq ?_
  simp only [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr ht),Real.sq_sqrt ht.le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {φ : UnitTorusMollifier} (b : MassBox φ)

def reading (i : Cutoff) (A : UnitTorusOperator) (m : ℝ) :=
  mean φ W A b.clip i.strength i.ε (b.ratio i) (m-1) / i.variance

theorem faces {l : Filter Cutoff} (he : Tendsto Cutoff.ε l (𝓝 0))
    (hq : Tendsto Cutoff.variance l (𝓝 0)) :
    ∀ᶠ j in l, ∀ A : UnitTorusOperator, ‖A‖ ≤ b.time j →
       100*b.B ≤ reading W b j A (b.ends j).1 ∧
       100*b.B ≤ -reading W b j A (b.ends j).2 := by
  let D := φ.exists_initialNoiseTest_scale.choose
  let L := b.c^2 * b.M
  let K := (4/3)*b.c^4*D^2
  have hM := b.pos.2.1
  have hc := b.pos.2.2.2
  have hL : 0 < L := by unfold L; positivity
  have h₁ : Tendsto (fun j => L*j.variance) l (𝓝 0) := by
    simpa using hq.const_mul L
  have h₂ : Tendsto (fun j => (4/3)*L^2*j.variance) l (𝓝 0) := by
    simpa using hq.const_mul ((4/3)*L^2)
  have h₃ : Tendsto (fun j : Cutoff => j.ε*(2*(φ.radius+3))) l (𝓝 0) := by
    simpa using he.mul_const (2*(φ.radius+3))
  filter_upwards [h₁.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    h₂.eventually (ge_mem_nhds zero_lt_one),h₃.eventually (gt_mem_nhds zero_lt_one)]
    with j hsmall hquad hclear
  intro A hA
  let τ := (b.ratio j * j.ε)^2
  let a := b.ratio j ^ 2 * b.M
  have hr := b.ratio_pos j
  have hj := j.variance_pos
  have ho : 0 < b.offset j := div_pos (mul_pos hM hj) (sq_pos_of_pos j.positive)
  have ht : τ * b.offset j = a*j.variance := by
    unfold τ MassBox.offset a
    have hε := j.positive
    field_simp
    ring
  have hal : a ≤ L := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hr.le (b.ratio_le j) 2) hM.le
  have hal' := mul_le_mul_of_nonneg_right hal hj.le
  have ha : 100*b.B + K + 1 ≤ a :=
    b.wide.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left j.ratio_bounds.1 hc.le) 2) hM.le)
  have ha0 : 0 ≤ a := by unfold a; positivity
  have hτ : |b.offset j| * τ ≤ 1/8 := by
    rw [abs_of_pos ho,mul_comm,ht]
    exact hal'.trans hsmall
  have hcl := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le (b.ratio_le j) 2) b.pos.2.2.1).trans b.localSize
  have test := φ.exists_initialNoiseTest_scale.choose_spec.2 j.ε j.positive hclear
  have herr := mean_error φ W (strength := j.strength)
    (ε := j.ε) (c := b.ratio j) (K := A) hA b.pos.2.2.1 j.positive hr hcl (C := b.offset j) hτ D test
  have herr' := mean_error φ W (strength := j.strength)
    (ε := j.ε) (c := b.ratio j) (K := A) hA b.pos.2.2.1 j.positive hr hcl (C := -b.offset j)
    (by rw [abs_neg]; exact hτ) D test
  have hb : (4/3)*b.ratio j^4*D^2 ≤ K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (b.ratio_le j) 4) (by norm_num)) (sq_nonneg _)
  have hq' : (4/3)*(a*j.variance)^2 ≤ j.variance := by
    calc
      _ ≤ (4/3)*(L*j.variance)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg ha0 hj.le) hal' 2) (by norm_num)
      _ = (4/3)*L^2*j.variance*j.variance := by ring
      _ ≤ _ := mul_le_of_le_one_left hj.le hquad
  have hwide := mul_le_mul_of_nonneg_right ha hj.le
  have hK := mul_le_mul_of_nonneg_right hb hj.le
  change (b.ratio j * j.ε)^2 * b.offset j = a*j.variance at ht
  rw [ht] at herr
  rw [mul_neg,ht,neg_sq] at herr'
  simp only [reading,MassBox.ends,sub_right_comm (1:ℝ) _ 1, sub_self, zero_sub,add_sub_cancel_left]
  rw [← neg_div,le_div_iff₀ hj,le_div_iff₀ hj]
  unfold Cutoff.variance at hK hq' hwide herr herr' ⊢
  constructor <;> linarith only [hK,hq',hwide,(abs_le.mp herr').1,(abs_le.mp herr).2]

theorem window_faces {ι : Type*} {l : Filter ι} {u : ℝ} {p : ι → Frame}
    (h : Window l u (fun n => (p n).i) (fun n => (p n).G)) :
    ∀ᶠ n in l, ∀ a : RealAxis.HeatSymbol,
      let i := (p n).i
      let A := green a (b.time i)
      100*b.B ≤ reading W b i A (b.ends i).1 ∧
      100*b.B ≤ -reading W b i A (b.ends i).2 := by
  have hh : Tendsto (fun n => (p n).i) l (map (fun n => (p n).i) l) := tendsto_map
  have he : Tendsto Cutoff.ε (map (fun n => (p n).i) l) (𝓝 0) := tendsto_map'_iff.mpr h.cutoff
  have hv : Tendsto Cutoff.variance (map (fun n => (p n).i) l) (𝓝 0) :=
    tendsto_map'_iff.mpr (Window.variance h)
  filter_upwards [hh.eventually (faces W b he hv)] with n hn a
  exact hn _ (norm_green a (b.time_positive _))

end Critical.VaryEndpoint.Micro
