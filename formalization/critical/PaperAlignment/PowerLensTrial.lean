import PaperAlignment.PowerLensFringe
import Critical.AnnulusFreeAssembly
import Critical.AnnulusFreeAdjust
import Critical.AnnulusFreeReady
noncomputable section

namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter
open scoped ENNReal FixedMass
local instance lensTrialannularCostPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option Elab.async false

variable {Ω α : Type*} [Fintype α] [MeasurableSpace Ω] {μ : Measure Ω}
  {r : Regions UnitTorus μ} {x : UnitTorus}
  {n L : ℕ} [NeZero n] {N θ C R g m : ℝ} {hm : 4*L ≤ n}
def Localized.lensRead (u : Localized r α x N θ C R g m n)
    (hm : 4*L ≤ n) {v : View n N θ} (ℒ : Lens v) (y : UnitTorus × UnitTorus) (z : Ω) : ℝ :=
  let f := ℒ.coeff x y
  linear Finset.univ f u.Y z + u.d₀⁻¹ * changes hm
    (fun a => Weight.moved f (u.shift a)) u.Y u.Z u.G u.H u.d u.e z

def Localized.lensInstall (u : Localized r α x N θ C R g m n)
    (hm : 4*L ≤ n) {v : View n N θ} (ℒ : Lens v) (y : UnitTorus × UnitTorus)
    (hp : Price N θ C) (hw : (2:ℝ)*L ≤ N^(θ/2)) :
    Trial r α x N θ C R g m hm := by
  let D := Weight.profile_bound.choose
  have hb (z : UnitTorus) : Weight.Controlled v.w (ℒ.beam x z) D :=
    ℒ.beam_control x z
  have h := Weight.amount (hm:=hm) hp v.positive v.dilation hw
    Weight.profile_bound.choose_spec.1 (hb y.1) (hb y.2)
  exact ⟨u.Y,u.Z,u.G,u.H,u.d,u.e,u.d₀,ℒ.coeff x y,
    fun a => Weight.moved (ℒ.coeff x y) (u.shift a),u.count,u.signal,u.noise,u.direct,u.conj,
    h.1,fun a => h.2.1 (u.shift a),fun a => h.2.2.1 _ (u.close a),h.2.2.2,
    u.mass,u.covariance,u.slope,u.dsmall,u.esmall⟩

end Critical.Tangent.FreeSum

namespace Critical.Tangent.FreeSum.Response
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance lensTrialannularWhirlBillFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 890000
set_option Elab.async false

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
theorem Ready.lensReads (hm : 4*L ≤ n) {v : View n N θ} (ℒ : Lens v) (y : UnitTorus × UnitTorus) :
    FreeSum.reads hm b.Y Z b.basis b.primitive b.D (ℒ.coeff x y) b.slope =ᵐ[μ]
      d.data.lensRead hm ℒ y := by
  have he : ∀ᵐ z ∂μ, ∀ k j : Cell n, k-j ∉ Set.range a →
      b.D k z (b.basis j) = 0 ∧ b.D k z (b.primitive j z) = 0 := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => ?_
    by_cases h : k-j ∈ Set.range a
    · exact .of_forall fun z hn => (hn h).elim
    exact ((d.re.direct j k h).and (d.re.paired j k h)).mono fun _ hz _ => hz
  filter_upwards [he] with z hz
  exact reads_eq hm b.Y Z b.basis b.primitive b.D d.re.embedding (ℒ.coeff x y)
    d.data.G d.data.H d.data.d d.data.e z
    (fun k j h => (hz k j h).1) (fun k j h => (hz k j h).2)
    (fun _ _ => (add_sub_cancel _ _).symm) (fun _ _ => (add_sub_cancel _ _).symm)

include d in
theorem Ready.lensOffset (hm : 4*L ≤ n) {v : View n N θ} (ℒ : Lens v) (y : UnitTorus × UnitTorus)
    (hp : Price N θ C) (hw : (2:ℝ)*L ≤ N^(θ/2))
    (hl : Clearance N θ C n L) (hr : 0 ≤ R)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    {J : Ω → ℝ} (hj : Bill μ J (Q^14*(P*R)))
    (hd : d₀ ≠ 0) (ht : b.fee N θ R g d₀ m ≤ τ)
    (hf : Measurable (FreeSum.reads hm b.Y Z b.basis b.primitive b.D (ℒ.coeff x y) d₀)) :
    Bill μ (fun z => FreeSum.reads hm b.Y Z b.basis b.primitive b.D
      (ℒ.coeff x y) d₀ z + J z) ((q)*(P*R + |m|/g)+τ) := by
  let u := d.data.lensInstall hm ℒ y hp hw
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
  filter_upwards [d.lensReads hm ℒ y] with z hz
  have ha := abs_pos.mp ((div_pos d.positive (by norm_num : (0:ℝ)<8)).trans_le d.slope)
  change FreeSum.reads hm b.Y Z b.basis b.primitive b.D (ℒ.coeff x y) d₀ z + J z =
    u.read z + J z + (b.slope-d₀)/d₀*(u.read z - linear Finset.univ u.f u.Y z)
  have hx : FreeSum.reads hm b.Y Z b.basis b.primitive b.D (ℒ.coeff x y) b.slope z =
    u.read z := hz
  rw [← hx]
  change _ = _ + _ + _ * (_ - linear Finset.univ (ℒ.coeff x y) b.Y z)
  rw [add_right_comm,add_left_inj]
  unfold FreeSum.reads whirl linear
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul,smul_eq_mul]
  field_simp
  ring


end Critical.Tangent.FreeSum.Response

end
