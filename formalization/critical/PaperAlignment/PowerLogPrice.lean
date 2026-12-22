import Critical.AnnulusFreeProbe
import Critical.AnnulusFreeProbeLaw
import Critical.AnnulusFreeShortage

/-! Retain the actual logarithmic factors instead of using a power allowance. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance logMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

def motionConstant (M : ℝ) :=
  1024 * (2*(|M|+1))^4 * (4*(256*(1+|M|))+3)^6 * (Turn.stop*normalPrice+1)

def motionLog (N M : ℝ) :=
  1024 * cellPrice N M * colours (depth N (256*(1+|M|)))^3 * (Turn.stop*normalPrice+1)

theorem motionConstant_nn (M : ℝ) : 0 ≤ motionConstant M := by
  have ht := Turn.stop_nonneg
  have hp : 0 ≤ normalPrice := ENNReal.toReal_nonneg
  unfold motionConstant
  positivity

theorem motionLog_le {N : ℝ} (hl : 1 ≤ Real.log N) (M : ℝ) :
    motionLog N M ≤ motionConstant M * (1+Real.log N)^10 := by
  let C := 256*(1+|M|)
  have ht := Turn.stop_nonneg
  have hp : 0 ≤ normalPrice := ENNReal.toReal_nonneg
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
  unfold motionLog
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1024))
    (pow_le_pow_left₀ (colours_nn _) hq 3) (pow_nonneg (colours_nn _) _) (by positivity))
      (by positivity : 0 ≤ Turn.stop*normalPrice+1)).trans_eq ?_
  unfold C motionConstant
  rw [mul_pow,←pow_mul,mul_pow]
  ring

namespace Response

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
theorem log_envelope_price {Y : Cell n → Ω → ℝ} {P : Cell n → Ω → E}
    (hm : 4*L ≤ n) (hl : Clearance N θ (c₁) n L) (hr : 0 ≤ R)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    (hd : g/4 ≤ |d₀|) (hi : (I.card:ℝ) ≤ colours (depth N (c₁))^2)
    (hp : 0 < g)
    (hY : Row r x (W) (4*cellPrice N M*R) Y) (hZ : Row r x (W) normalPrice Z)
    (hP : ∀ i, Bill μ (fun z => ‖P i z‖) (Turn.stop*(4*cellPrice N M*R)))
    (hg : ∀ i ∈ I, Measurable[r.info (closedBall (tile x i) (W))] (fun z => ‖P i z‖)) :
    Bill μ (localEnvelope hm Y Z P I d₀) (motionLog N M*((N^θ)⁻¹*R/g)) := by
  let c := colours (depth N (c₁))
  let s := (FreeSum.size L)⁻¹
  let B := 4*cellPrice N M*R
  let K := Turn.stop*B * (c*(16*normalPrice*s)) + c*(16*B*s)
  have he (i : I) : Bill μ (fun z => ‖P i z‖ * |shell hm Z i z| +
      |shell hm Y i z|) K := by
    have hu := hZ.indep_shell hm hl.width hs i (hg i i.property)
    exact ((hP i).indep_product
      (bill_absolute (hZ.shell_bill hm hl.annular hl.distance i))
      (hu.comp measurable_id measurable_id.abs)).add
        (bill_absolute (hY.shell_bill hm hl.annular hl.distance i))
  have hsum := ((Bill.sum he).scale |d₀⁻¹|)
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
  have hz : 0 ≤ normalPrice := hZ.nn
  have hs' : 0 ≤ s := inv_nonneg.mpr (size_pos hl.annular).le
  have hu : s ≤ 4*(N^θ)⁻¹ := hl.price
  refine hsum.mono ?_
  change |d₀⁻¹| * ((I.card:ℝ) * K) ≤ _
  refine le_trans (b:=4/g * (c^2 * (Turn.stop*B * (c*(16*normalPrice*(4*(N^θ)⁻¹))) +
    c*(16*B*(4*(N^θ)⁻¹))))) ?_ ?_
  · unfold K
    gcongr
  unfold motionLog c B
  exact le_of_eq (by ring)
end Response
end Critical.Tangent.FreeSum
