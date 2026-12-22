import Critical.InitialScreen

/-!
# Initial means in the interior of the physical mass interval

The microscopic estimate is uniform over the entire interval, including
points chosen by the nested-interval construction. The radius oscillation
from the integer part of the cutoff is absorbed by its lower bound c/e.
-/
noncomputable section
namespace Critical.MassBox
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} (b : MassBox φ)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def faceError := (4/3)*b.c^4*φ.exists_initialNoiseTest_scale.choose^2 + 1

theorem time_offset (i : Cutoff) :
    b.time i * b.offset i = b.ratio i^2*b.M*i.variance := by
  have he := i.positive
  unfold time offset
  field_simp
  ring

/-- The deterministic scalar correction is quadratic in the size of
the whole box and is bounded by one in units of q for small cutoffs. -/
theorem initial_error {u : ℝ} :
    ∀ᶠ i in Cutoff.approach u, ∀ x ∈ Set.Icc (b.ends i).1 (b.ends i).2,
      |b.value W i x + b.time i*(x-1)/i.variance| ≤ b.faceError := by
  let D := φ.exists_initialNoiseTest_scale.choose
  let L := b.c^2 * b.M
  have hM := b.pos.2.1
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
    with i hsmall hquad hclear
  intro x hx
  have hr := b.ratio_pos i
  have hv := i.variance_pos
  have ht := b.time_positive i
  have hx' : |x-1| ≤ b.offset i := by
    change 1-b.offset i ≤ x ∧ x ≤ 1+b.offset i at hx
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have hratio := pow_le_pow_left₀ hr.le (b.ratio_le i) 2
  have hs : b.time i * |x-1| ≤ L*i.variance := by
    refine (mul_le_mul_of_nonneg_left hx' ht.le).trans ?_
    rw [b.time_offset]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio hM.le) hv.le
  have hc : |x-1| * (b.ratio i*i.ε)^2 ≤ 1/8 := by
    rw [mul_comm]
    exact hs.trans hsmall
  have hcl := (mul_le_mul_of_nonneg_left hratio b.pos.2.2.1).trans b.localSize
  have test := φ.exists_initialNoiseTest_scale.choose_spec.2 i.ε i.positive hclear
  have herr := microscopicInitialMean_error φ W (m := 1) (strength := i.strength)
    zero_lt_one b.pos.2.2.1 i.positive hr hcl hc D test
  have hb : (4/3)*b.ratio i^4*D^2 ≤ (4/3)*b.c^4*D^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (b.ratio_le i) 4) (by norm_num)) (sq_nonneg _)
  have hq' : (4/3)*(b.time i*(x-1))^2 ≤ i.variance := by
    calc
      _ = (4/3)*(b.time i*|x-1|)^2 := by rw [mul_pow,mul_pow,sq_abs]
      _ ≤ (4/3)*(L*i.variance)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg ht.le (abs_nonneg _)) hs 2) (by norm_num)
      _ = (4/3)*L^2*i.variance*i.variance := by ring
      _ ≤ _ := mul_le_of_le_one_left hv.le hquad
  rw [value,← add_div,abs_div,abs_of_pos hv,div_le_iff₀ hv,faceError,add_mul,one_mul]
  exact herr.trans (add_le_add (mul_le_mul_of_nonneg_right hb hv.le) hq')

theorem interior_of_fraction {u c : ℝ} (hc : 0 ≤ c)
    (hw : 5*b.B+b.faceError ≤ c*((b.c*Real.exp (-1))^2*b.M)) :
    ∀ᶠ i in Cutoff.approach u, ∀ x ∈ Set.Icc (b.ends i).1 (b.ends i).2,
      |b.value W i x| < 5*b.B → |x-1| < c*b.offset i := by
  filter_upwards [b.initial_error W] with i hi
  intro x hx h
  have hh : |b.time i*(x-1)/i.variance| < 5*b.B+b.faceError := by
    have hb := (abs_sub (b.value W i x + b.time i*(x-1)/i.variance)
      (b.value W i x)).trans_lt (add_lt_add_of_le_of_lt (hi x hx) h)
    rwa [add_sub_cancel_left,add_comm b.faceError] at hb
  have ht := b.time_positive i
  have hv := i.variance_pos
  have hr : (b.c*Real.exp (-1))^2*b.M ≤ b.ratio i^2*b.M :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg b.pos.2.2.2.le (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left i.ratio_bounds.1 b.pos.2.2.2.le) 2) b.pos.2.1.le
  rw [abs_div,abs_of_pos hv,abs_mul,abs_of_pos ht,div_lt_iff₀ hv] at hh
  have hstrict : b.time i * |x-1| < b.time i * (c*b.offset i) := by
    rw [mul_left_comm (b.time i) c,b.time_offset,← mul_assoc c]
    exact hh.trans_le (mul_le_mul_of_nonneg_right
      (hw.trans (mul_le_mul_of_nonneg_left hr hc)) hv.le)
  exact lt_of_not_ge fun hn => not_le_of_gt hstrict (mul_le_mul_of_nonneg_left hn ht.le)

theorem interior_quantitative {u : ℝ} :
    ∃ c ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ i in Cutoff.approach u,
      ∀ x ∈ Set.Icc (b.ends i).1 (b.ends i).2,
      |b.value W i x| < 5*b.B → |x-1| ≤ c*b.offset i := by
  let H := (b.c*Real.exp (-1))^2*b.M
  let c := (5*b.B+b.faceError)/H
  have hB := b.pos.1
  have hp := b.pos.2.2.2
  have hM := b.pos.2.1
  have hH : 0 < H := by unfold H; positivity
  have hc : 0 < c := by unfold c faceError; positivity
  have hl : c < 1 := by
    unfold c
    rw [div_lt_iff₀ hH,one_mul]
    unfold faceError H
    linarith only [hB,b.wide]
  have hw : 5*b.B+b.faceError ≤ c*H := (div_mul_cancel₀ _ hH.ne').symm.le
  refine ⟨c,⟨hc,hl⟩,?_⟩
  filter_upwards [b.interior_of_fraction W hc.le hw] with i hi
  exact fun x hx h => (hi x hx h).le

theorem interior {u : ℝ} :
    ∀ᶠ i in Cutoff.approach u, ∀ x ∈ Set.Icc (b.ends i).1 (b.ends i).2,
      |b.value W i x| < 5*b.B → |x-1| < b.offset i := by
  obtain ⟨c,hc,h⟩ := b.interior_quantitative (u := u) W
  filter_upwards [h] with i hi
  intro x hx hv
  have ho : 0 < b.offset i :=
    div_pos (mul_pos b.pos.2.1 i.variance_pos) (sq_pos_of_pos i.positive)
  exact (hi x hx hv).trans_lt (mul_lt_of_lt_one_left ho hc.2)

/-- The stronger mass choice in the manuscript gives the inner half. -/
theorem interior_half {u : ℝ}
    (hw : 2*(5*b.B+b.faceError) ≤ (b.c*Real.exp (-1))^2*b.M) :
    ∀ᶠ i in Cutoff.approach u, ∀ x ∈ Set.Icc (b.ends i).1 (b.ends i).2,
      |b.value W i x| < 5*b.B → |x-1| < b.offset i/2 := by
  filter_upwards [b.interior_of_fraction W (by norm_num : (0:ℝ) ≤ 1/2)
    (by linarith only [hw])] with i hi
  intro x hx h
  exact (hi x hx h).trans_eq (by ring)

end Critical.MassBox
