import Critical.Window
import Critical.Dyadic
import FixedMass.InitialMean

/-! §§7 and 12. The two initial means use the actual terminal strength
and the microscopic radius c₀ exp(-⌊L⌋-1). The fixed-strength endpoint
lemma does not suffice for this moving parameter. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

namespace Cutoff
variable (i : Cutoff)
def last := Nat.log 2 ⌊i.length⌋₊

theorem dyadic (h : 1 ≤ i.length) :
    scale i.last ≤ i.length ∧ i.length < 2 * scale i.last := by
  have hn : 0 < ⌊i.length⌋₊ := Nat.floor_pos.mpr h
  have h₁ := Nat.pow_log_le_self 2 hn.ne'
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊i.length⌋₊
  rw [pow_succ, mul_comm] at h₂
  unfold scale last
  constructor
  · exact (show ((2:ℝ)^Nat.log 2 ⌊i.length⌋₊) ≤ (⌊i.length⌋₊:ℝ) by exact_mod_cast h₁).trans
      (Nat.floor_le i.length_pos.le)
  · refine (Nat.lt_floor_add_one i.length).trans_le ?_
    exact_mod_cast h₂

def variance := (coupling i.strength i.ε)^2

theorem variance_pos : 0 < i.variance :=
  sq_pos_of_pos (div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos))

theorem variance_zero {u : ℝ} : Tendsto variance (approach u) (𝓝 0) := by
  have he := (tendsto_iff.mp
    (show Tendsto id (approach u) (approach u) from tendsto_id)).2
  have hy : Tendsto y (approach u) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [he.eventually (le_mem_nhds (show (-1:ℝ) < 0 by norm_num)),
      length_tendsto.eventually (eventually_ge_atTop (b-u+1)),
      length_tendsto.eventually (eventually_ge_atTop 1)] with j hj h₁ h₂
    change -1 ≤ error u j at hj
    unfold error at hj
    linarith [Real.log_nonneg h₂]
  have hid : variance = fun j => 2 * Real.pi ^ 2 / j.y := by
    funext j
    change (j.strength / Real.sqrt j.length)^2 = _ / (2 * Real.pi^2 * j.length / j.strength^2)
    rw [div_pow, Real.sq_sqrt j.length_pos.le]
    have hm := j.coupling_pos
    have hl := j.length_pos
    field_simp
    ring
  rw [hid]
  simpa only [div_eq_mul_inv,mul_zero] using
    (tendsto_inv_atTop_zero.comp hy).const_mul (2 * Real.pi^2)

def stripRatio := Real.exp (i.length - (⌊i.length⌋₊+1:ℝ))

theorem ratio_bounds : Real.exp (-1) ≤ i.stripRatio ∧ i.stripRatio ≤ 1 := by
  unfold stripRatio
  exact ⟨Real.exp_le_exp.mpr (by linarith [Nat.floor_le i.length_pos.le]),
    Real.exp_le_one_iff.mpr (by linarith [Nat.lt_floor_add_one i.length])⟩

theorem radius_eq (c : ℝ) :
    c * i.stripRatio * i.ε = c * Real.exp (-(⌊i.length⌋₊+1:ℝ)) := by
  have hl : Real.exp i.length = 1 / i.ε := Real.exp_log (one_div_pos.mpr i.positive)
  rw [stripRatio,Real.exp_sub,hl,Real.exp_neg]
  have hh := i.positive
  field_simp
  ring
end Cutoff

/-- B is the cap in q units. M is C_m. The fixed outer interval is
centered at 1 because the free kinetic operator contains the unit mass. -/
structure MassBox (φ : UnitTorusMollifier) where
  B : ℝ
  M : ℝ
  clip : ℝ
  c : ℝ
  pos : 0 < B ∧ 0 < M ∧ 0 ≤ clip ∧ 0 < c
  localSize : clip*c^2 ≤ 1/8
  wide : 100*B + (4/3)*c^4*φ.exists_initialNoiseTest_scale.choose^2 + 1 ≤
    (c * Real.exp (-1))^2 * M

namespace MassBox
variable {φ : UnitTorusMollifier} (b : MassBox φ)
    {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)

def ratio := b.c * i.stripRatio
theorem ratio_pos : 0 < b.ratio i :=
  mul_pos b.pos.2.2.2 (Real.exp_pos _)
theorem ratio_le : b.ratio i ≤ b.c :=
  mul_le_of_le_one_right b.pos.2.2.2.le i.ratio_bounds.2

def offset := b.M * i.variance / i.ε^2
def ends : ℝ × ℝ := (1-b.offset i,1+b.offset i)
def value (m : ℝ) :=
  microscopicInitialMean φ W 1 b.clip i.strength i.ε (b.ratio i) (m-1)
    zero_lt_one i.positive (b.ratio_pos i) / i.variance

theorem ordered : (b.ends i).1 ≤ (b.ends i).2 := by
  have h := div_nonneg (mul_nonneg b.pos.2.1.le i.variance_pos.le) (sq_nonneg i.ε)
  simp only [ends,offset]
  linarith only [h]

theorem outer {u : ℝ} : ∀ᶠ j in Cutoff.approach u,
    -((1+b.M) * Real.exp (2*j.length)) ≤ (b.ends j).1 ∧
    (b.ends j).2 ≤ (1+b.M) * Real.exp (2*j.length) := by
  filter_upwards [Cutoff.variance_zero.eventually (ge_mem_nhds zero_lt_one)] with j hj
  have he : 1 ≤ Real.exp (2*j.length) := Real.one_le_exp (by linarith [j.length_pos])
  have hd : b.offset j ≤ b.M * Real.exp (2*j.length) := by
    rw [two_mul,Real.exp_add,show Real.exp j.length = 1 / j.ε from
      Real.exp_log (one_div_pos.mpr j.positive),← sq,div_pow,one_pow,offset,
      ← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right b.pos.2.1.le hj) (sq_nonneg _)
  simp only [ends]
  constructor <;> linarith only [he,hd]

/-- Initial-face estimate in units of q, at the two outer physical masses. -/
theorem faces {u : ℝ} : ∀ᶠ j in Cutoff.approach u,
    100*b.B ≤ b.value W j (b.ends j).1 ∧ 100*b.B ≤ -b.value W j (b.ends j).2 := by
  let D := φ.exists_initialNoiseTest_scale.choose
  let L := b.c^2 * b.M
  let K := (4/3)*b.c^4*D^2
  have hM := b.pos.2.1
  have hc := b.pos.2.2.2
  have hL : 0 < L := by unfold L; positivity
  have hq := Cutoff.variance_zero (u := u)
  have he := (Cutoff.tendsto_iff.mp
    (show Tendsto id (Cutoff.approach u) (Cutoff.approach u) from tendsto_id)).1
  have h₁ : Tendsto (fun j => L*j.variance) (Cutoff.approach u) (𝓝 0) := by
    simpa using hq.const_mul L
  have h₂ : Tendsto (fun j => (4/3)*L^2*j.variance) (Cutoff.approach u) (𝓝 0) := by
    simpa using hq.const_mul ((4/3)*L^2)
  have h₃ : Tendsto (fun j : Cutoff => j.ε*(2*(φ.radius+3))) (Cutoff.approach u) (𝓝 0) := by
    simpa using he.mul_const (2*(φ.radius+3))
  filter_upwards [h₁.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    h₂.eventually (ge_mem_nhds zero_lt_one),h₃.eventually (gt_mem_nhds zero_lt_one)]
    with j hsmall hquad hclear
  let τ := (b.ratio j * j.ε)^2
  let a := b.ratio j ^ 2 * b.M
  have hr := b.ratio_pos j
  have hj := j.variance_pos
  have ho : 0 < b.offset j := div_pos (mul_pos hM hj) (sq_pos_of_pos j.positive)
  have ht : τ * b.offset j = a*j.variance := by
    unfold τ offset a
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
  have herr := microscopicInitialMean_error φ W (m := 1) (strength := j.strength)
    zero_lt_one b.pos.2.2.1 j.positive hr hcl (C := b.offset j) hτ D test
  have herr' := microscopicInitialMean_error φ W (m := 1) (strength := j.strength)
    zero_lt_one b.pos.2.2.1 j.positive hr hcl (C := -b.offset j)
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
  simp only [value,ends,sub_right_comm (1:ℝ) _ 1, sub_self, zero_sub,add_sub_cancel_left]
  rw [← neg_div,le_div_iff₀ hj,le_div_iff₀ hj]
  unfold Cutoff.variance at hK hq' hwide herr herr' ⊢
  constructor <;> linarith only [hK,hq',hwide,(abs_le.mp herr').1,(abs_le.mp herr).2]
end MassBox
end Critical
