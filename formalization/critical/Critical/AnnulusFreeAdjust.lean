import Critical.AnnulusFreeReady

/-! Keep the actual denominator when replacing a global field by a local derivative.  The two measured scalar differences are charged separately. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Response
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularWhirlBillFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {E Ω α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n L : ℕ} [NeZero n] [Fintype α]
    {r : Regions UnitTorus μ} {x : UnitTorus} {N θ C R g : ℝ}
    {a : α → Cell n} {b : Response μ n E} {Z : Cell n → Ω → ℝ}
local notation "Q" => allowance N θ
local notation "W" => C*Real.log N/n

local notation "P" => (N^θ)⁻¹
local notation "q" => (N^θ)^(1/8:ℝ)

variable {m d₀ τ : ℝ} (d : b.Ready r x N θ C R g a Z)

def fee (b : Response μ n E) (N θ R g d₀ m : ℝ) :=
  (N^θ)^(1/8:ℝ) * (|b.variation-m|/g) +
    |(b.slope-d₀)/d₀| *
      ((N^θ)^(1/8:ℝ) * ((N^θ)⁻¹*R + |b.variation|/g) + 16*(allowance N θ)^3*R)

omit [IsProbabilityMeasure μ] in
theorem fee_nn (hn : 0 < N) (hg : 0 < g) (hr : 0 ≤ R) :
    0 ≤ b.fee N θ R g d₀ m := by
  unfold fee allowance
  positivity

omit [IsProbabilityMeasure μ] in
theorem adjust (hg : 0 < g) (hn : 0 < N)
    (ht : b.fee N θ R g d₀ m ≤ τ) :
    (q)*(P*R + |b.variation|/g) +
      |(b.slope-d₀)/d₀| * ((q)*(P*R + |b.variation|/g) + 16*Q^3*R) ≤
      (q)*(P*R + |m|/g) + τ := by
  refine le_trans ?_ (add_le_add le_rfl ht)
  have he := abs_add_le (b.variation-m) m
  rw [sub_add_cancel] at he
  have ha := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hg.le)
    (show 0 ≤ (q) by positivity)
  rw [add_div] at ha
  unfold fee
  linarith only [ha]

include d in
theorem Ready.offset (hm : 4*L ≤ n) (v : View n N θ) (y : UnitTorus × UnitTorus)
    (hp : Price N θ C) (hw : (2:ℝ)*L ≤ N^(θ/2))
    (hl : Clearance N θ C n L) (hr : 0 ≤ R)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    {J : Ω → ℝ} (hj : Bill μ J (Q^14*(P*R)))
    (hd : d₀ ≠ 0) (ht : b.fee N θ R g d₀ m ≤ τ)
    (hf : Measurable (FreeSum.reads hm b.Y Z b.basis b.primitive b.D (v.coeff x y) d₀)) :
    Bill μ (fun z => FreeSum.reads hm b.Y Z b.basis b.primitive b.D
      (v.coeff x y) d₀ z + J z) ((q)*(P*R + |m|/g)+τ) := by
  let u := d.data.install hm v y hp hw
  have hq : 0 ≤ Q := le_trans (by norm_num) hl.large
  have hu := u.with_bias hl hr d.positive hs hj
  have hv := u.estimate hl hr d.positive hs
  have h₀ : Bill μ (linear Finset.univ u.f u.Y) (16*Q^3*R) := by
    refine (u.signal.linear_bill hl.distance hq u.f u.energy).mono ?_
    exact (mul_le_mul_of_nonneg_right hl.palette (by positivity)).trans_eq (by ring)
  have he := (hu.add ((hv.sub h₀).scale ((b.slope-d₀)/d₀))).mono
    (adjust d.positive hl.positive ht)
  refine ⟨he.nn,hf.add hj.meas,?_⟩
  apply le_trans _ he.bound
  apply (eLpNorm_congr_ae _).le
  filter_upwards [d.reads hm v y] with z hz
  have ha := abs_pos.mp ((div_pos d.positive (by norm_num : (0:ℝ)<8)).trans_le d.slope)
  change FreeSum.reads hm b.Y Z b.basis b.primitive b.D (v.coeff x y) d₀ z + J z =
    u.read z + J z + (b.slope-d₀)/d₀*(u.read z - linear Finset.univ u.f u.Y z)
  have hx : FreeSum.reads hm b.Y Z b.basis b.primitive b.D (v.coeff x y) b.slope z =
    u.read z := hz
  rw [← hx]
  change _ = _ + _ + _ * (_ - linear Finset.univ (v.coeff x y) b.Y z)
  rw [add_right_comm,add_left_inj]
  unfold FreeSum.reads whirl linear
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul,smul_eq_mul]
  field_simp
  ring

end Critical.Tangent.FreeSum.Response
