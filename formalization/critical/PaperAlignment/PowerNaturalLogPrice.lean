import PaperAlignment.PowerNaturalBill
import Critical.AnnulusFreeProbe
import Critical.AnnulusFreeProbeLaw
import Critical.AnnulusFreeShortage

/-! Retain the actual logarithmic factors instead of using a power allowance. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance naturalPowerMotionPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

def naturalPowerConstant (q : ℕ) (M : ℝ) :=
  (64 * NaturalOrder.coeff q) * (2*(|M|+1))^4 * (4*(256*(1+|M|))+3)^6 * (Turn.stop*(NaturalOrder.normalPrice q)+1)

def naturalPowerLog (q : ℕ) (N M : ℝ) :=
  (64 * NaturalOrder.coeff q) * cellPrice N M * colours (depth N (256*(1+|M|)))^3 * (Turn.stop*(NaturalOrder.normalPrice q)+1)

theorem naturalPowerConstant_nn (q : ℕ) (M : ℝ) : 0 ≤ naturalPowerConstant q M := by
  have ht := Turn.stop_nonneg
  have hη := NaturalOrder.coeff_nn q
  have hp : 0 ≤ (NaturalOrder.normalPrice q) := ENNReal.toReal_nonneg
  unfold naturalPowerConstant
  positivity

theorem naturalPowerLog_le (q : ℕ) {N : ℝ} (hl : 1 ≤ Real.log N) (M : ℝ) :
    naturalPowerLog q N M ≤ naturalPowerConstant q M * (1+Real.log N)^10 := by
  let C := 256*(1+|M|)
  have ht := Turn.stop_nonneg
  have hη := NaturalOrder.coeff_nn q
  have hp : 0 ≤ (NaturalOrder.normalPrice q) := ENNReal.toReal_nonneg
  have hu := zero_le_one.trans hl
  have hc : 0 ≤ C := by unfold C; positivity
  have hs : cellPrice N M ≤ (2*(|M|+1)*(1+Real.log N))^4 := by
    unfold cellPrice
    rw [abs_mul,abs_of_nonneg hu]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hu,abs_nonneg M]) _
  have hq : colours (depth N C) ≤ ((4*C+3)*(1+Real.log N))^2 := by
    unfold colours depth
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(C*Real.log N)),hc,hu]
  unfold naturalPowerLog
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ (64 * NaturalOrder.coeff q)))
    (pow_le_pow_left₀ (colours_nn _) hq 3) (pow_nonneg (colours_nn _) _) (by positivity))
      (by positivity : 0 ≤ Turn.stop*(NaturalOrder.normalPrice q)+1)).trans_eq ?_
  unfold C naturalPowerConstant
  rw [mul_pow,←pow_mul,mul_pow]
  ring

theorem NaturalOrder.Bill.absolute {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℕ} {f : Ω → ℝ} {B : ℝ} (h : NaturalOrder.Bill q μ f B) :
    NaturalOrder.Bill q μ (fun z => |f z|) B := by
  refine ⟨h.nn,h.meas.abs,?_⟩
  simpa only [Real.norm_eq_abs] using ((eLpNorm_norm (μ:=μ) (p:=NaturalOrder.order q) (f:=f)).le.trans h.bound)

namespace Response
variable {q : ℕ}

variable {E T Ω α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n L : ℕ} [NeZero n] [Fintype α]
    {r : Regions UnitTorus μ} {x : UnitTorus} {N θ C R g d₀ : ℝ}
    {a : α → Cell n} {b : Response μ n E} {Z : Cell n → Ω → ℝ}
    {A : E →L[ℝ] T} {I : Finset (Cell n)}

variable {M : ℝ}
local notation "c₁" => 256*(1+|M|)
local notation "W" => (c₁)*Real.log N/n

omit [NormedSpace ℝ E] in
theorem naturalPower_envelope_price {Y : Cell n → Ω → ℝ} {P : Cell n → Ω → E}
    (hm : 4*L ≤ n) (hl : Clearance N θ (c₁) n L) (hr : 0 ≤ R)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    (hd : g/4 ≤ |d₀|) (hi : (I.card:ℝ) ≤ colours (depth N (c₁))^2)
    (hp : 0 < g)
    (hY : NaturalOrder.Row q r x (W) (4*cellPrice N M*R) Y) (hZ : NaturalOrder.Row q r x (W) (NaturalOrder.normalPrice q) Z)
    (hP : ∀ i, NaturalOrder.Bill q μ (fun z => ‖P i z‖) (Turn.stop*(4*cellPrice N M*R)))
    (hg : ∀ i ∈ I, Measurable[r.info (closedBall (tile x i) (W))] (fun z => ‖P i z‖)) :
    NaturalOrder.Bill q μ (localEnvelope hm Y Z P I d₀) (naturalPowerLog q N M*((N^θ)⁻¹*R/g)) := by
  let c := colours (depth N (c₁))
  let s := (FreeSum.size L)⁻¹
  let B := 4*cellPrice N M*R
  let K := Turn.stop*B * (c*(NaturalOrder.coeff q*(NaturalOrder.normalPrice q)*s)) + c*(NaturalOrder.coeff q*B*s)
  have he (i : I) : NaturalOrder.Bill q μ (fun z => ‖P i z‖ * |shell hm Z i z| +
      |shell hm Y i z|) K := by
    have hu := hZ.indep_shell hm hl.width hs i (hg i i.property)
    exact ((hP i).indep_product
      (NaturalOrder.Bill.absolute (hZ.shell_bill hm hl.annular hl.distance i))
      (hu.comp measurable_id measurable_id.abs)).add
        (NaturalOrder.Bill.absolute (hY.shell_bill hm hl.annular hl.distance i))
  have hsum := ((NaturalOrder.Bill.sum he).scale |d₀⁻¹|)
  rw [abs_abs] at hsum
  have h₁ := hl.positive
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at hsum
  unfold localEnvelope
  simp_rw [← Finset.sum_attach I]
  have hd' : |d₀⁻¹| ≤ 4/g := by
    rw [abs_inv,← one_div,div_le_div_iff₀ (by linarith) hp]
    linarith only [hd]
  have hc : 0 ≤ c := colours_nn _
  have hb : 0 ≤ B := hY.nn
  have ht := Turn.stop_nonneg
  have hη := NaturalOrder.coeff_nn q
  have hz : 0 ≤ (NaturalOrder.normalPrice q) := hZ.nn
  have hs' : 0 ≤ s := inv_nonneg.mpr (size_pos hl.annular).le
  have hu : s ≤ 4*(N^θ)⁻¹ := hl.price
  refine hsum.mono ?_
  change |d₀⁻¹| * ((I.card:ℝ) * K) ≤ _
  refine le_trans (b:=4/g * (c^2 * (Turn.stop*B * (c*(NaturalOrder.coeff q*(NaturalOrder.normalPrice q)*(4*(N^θ)⁻¹))) +
    c*(NaturalOrder.coeff q*B*(4*(N^θ)⁻¹))))) ?_ ?_
  · unfold K
    gcongr
  unfold naturalPowerLog c B
  exact le_of_eq (by ring)
end Response
end Critical.Tangent.FreeSum

namespace Critical.Tangent.FreeSum
open Filter Topology
set_option maxHeartbeats 470000

theorem naturalPower_budget (q : ℕ) (M N : ℝ) {θ : ℝ} (ht : 0 < θ) :
    ∀ᶠ A in atTop, ∀ {g H D : ℝ}, 0 < g → 1 ≤ g*A → 0 ≤ H → 0 ≤ D →
      naturalPowerLog q A M * ((A^θ)⁻¹*(D + Real.exp (-A)*H/2)/g) ≤
        naturalPowerConstant q M * (1+Real.log A)^10 * (D/(g*A^θ)) + A^(-N)*H := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N+11) 1 zero_lt_one).const_mul
    (naturalPowerConstant q M)
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with A he ha hl g H D hg hu hh hd
  have ha' := zero_lt_one.trans_le ha
  have hc := naturalPowerConstant_nn q M
  have hl' := zero_le_one.trans hl
  have hr : 1+Real.log A ≤ A := by linarith only [Real.log_le_sub_one_of_pos ha']
  have hb : (A^θ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow ha ht.le)
  have hg' : g⁻¹ ≤ A := by rw [←one_div,div_le_iff₀ hg,mul_comm]; exact hu
  have hv : naturalPowerConstant q M * A^11 * Real.exp (-A) ≤ A^(-N) := by
    rw [Real.rpow_neg ha'.le,← one_div,le_div_iff₀ (by positivity)]
    rw [Real.rpow_add ha',show (11:ℝ) = ((11:ℕ):ℝ) by norm_num,Real.rpow_natCast,neg_one_mul] at he
    exact le_trans (le_of_eq (by ring)) he
  refine (mul_le_mul_of_nonneg_right (naturalPowerLog_le q hl M) (by positivity :
    0 ≤ (A^θ)⁻¹*(D + Real.exp (-A)*H/2)/g)).trans ?_
  let U := naturalPowerConstant q M * (1+Real.log A)^10
  have hU : 0 ≤ U := by unfold U; positivity
  have hsplit : U*((A^θ)⁻¹*(D + Real.exp (-A)*H/2)/g) =
      U*(D/(g*A^θ)) + U*((A^θ)⁻¹*(Real.exp (-A)*H/2)*g⁻¹) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hsplit]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ naturalPowerConstant q M * A^10 * (1*(Real.exp (-A)*H)*A) := by
      unfold U
      have h₂ : Real.exp (-A)*H/2 ≤ Real.exp (-A)*H := half_le_self (by positivity)
      gcongr
    _ = naturalPowerConstant q M * A^11 * Real.exp (-A) * H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hv hh

end Critical.Tangent.FreeSum


