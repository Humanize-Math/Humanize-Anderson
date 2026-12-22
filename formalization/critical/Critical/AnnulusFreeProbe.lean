import Critical.AnnulusFreeRestricted

/-! Local finite-dimensional or Hilbert-space observation of the true
motion.  Locality is imposed only on the norm of the primitive, not
on the unrestricted direction in the entire noise space. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Response
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularCostProbeBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

private theorem scale_bound {Q K R g d₀ m P c s : ℝ} (hq : 4096 ≤ Q)
    (hk : 1 ≤ K) (hk' : 2*K^2 ≤ Q) (hr : 0 ≤ R) (hg : 0 < g) (hd : g/4 ≤ |d₀|)
    (hm : 0 ≤ m) (hm' : m ≤ Q) (hp : 0 ≤ P) (hc : 0 ≤ c) (hc' : c ≤ Q)
    (hs : 0 ≤ s) (hs' : s ≤ 4*P) :
    |d₀⁻¹| * (m * (K * R * (c*(16*Q*s)) + c*(16*(Q*R)*s))) ≤
      Q^6*(P*R/g) := by
  have hh : 1 ≤ Q := by linarith
  have hkq : K ≤ Q := by nlinarith
  have h₀ : |d₀⁻¹| ≤ 4/g := by
    rw [abs_inv,← one_div,div_le_div_iff₀ (by linarith) hg]
    linarith
  calc
    _ ≤ 4/g * (Q * (Q * R * (Q*(16*Q*(4*P))) + Q*(16*(Q*R)*(4*P)))) := by gcongr
    _ = (256*(Q^4 + Q^3)) * (P*R/g) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh₁ : Q^3 ≤ Q^4 := pow_le_pow_right₀ hh (by decide)
      have hh₂ : 512*Q^4 ≤ Q^6 := by
        calc
          _ ≤ Q^2 * Q^4 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          _ = _ := by ring
      linarith

variable {E T Ω α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n L : ℕ} [NeZero n] [Fintype α]
    {r : Regions UnitTorus μ} {x : UnitTorus} {N θ C R g d₀ : ℝ}
    {a : α → Cell n} {b : Response μ n E} {Z : Cell n → Ω → ℝ}
    {A : E →L[ℝ] T} {I : Finset (Cell n)}

local notation "Q" => allowance N θ
local notation "W" => C*Real.log N/n

omit [NormedSpace ℝ E] in
theorem envelope_price {K : ℝ} {Y : Cell n → Ω → ℝ} {P : Cell n → Ω → E}
    (hm : 4*L ≤ n) (hl : Clearance N θ C n L) (hr : 0 ≤ R)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    (hd : g/4 ≤ |d₀|) (hi : (I.card:ℝ) ≤ Q)
    (hK : 1 ≤ K) (hk : 2*K^2 ≤ Q) (hp : 0 < g)
    (hY : Row r x (W) (Q*R) Y) (hZ : Row r x (W) Q Z)
    (hP : ∀ i, Bill μ (fun z => ‖P i z‖) (K*R))
    (hg : ∀ i ∈ I, Measurable[r.info (closedBall (tile x i) (W))] (fun z => ‖P i z‖)) :
    Bill μ (localEnvelope hm Y Z P I d₀) (Q^6*((N^θ)⁻¹*R/g)) := by
  let c := colours (depth N C)
  let s := (FreeSum.size L)⁻¹
  let M := K * R * (c*(16*Q*s)) + c*(16*(Q*R)*s)
  have he (i : I) : Bill μ (fun z => ‖P i z‖ * |shell hm Z i z| +
      |shell hm Y i z|) M := by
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
  exact hsum.mono (scale_bound hl.large hK hk hr hp hd (by positivity) hi
    (by positivity) (colours_nn _) hl.palette (inv_nonneg.mpr (size_pos hl.annular).le) hl.price)

theorem Ready.local_price (d : b.Ready r x N θ C R g a Z)
    (hm : 4*L ≤ n) (hl : Clearance N θ C n L) (hr : 0 ≤ R)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    (hd : g/4 ≤ |d₀|) (hi : (I.card:ℝ) ≤ Q)
    (hg : ∀ i ∈ I, Measurable[r.info (closedBall (tile x i) (W))] (fun z => ‖b.primitive i z‖)) :
    Bill μ (localEnvelope hm b.Y Z b.primitive I d₀) (Q^6*((N^θ)⁻¹*R/g)) := by
  exact envelope_price hm hl hr hs hd hi d.pos d.room d.positive d.signal d.noise d.primitive hg

theorem Ready.projected (d : b.Ready r x N θ C R g a Z)
    (hm : 4*L ≤ n) (hl : Clearance N θ C n L) (hr : 0 ≤ R)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    (hd : g/4 ≤ |d₀|) (hi : (I.card:ℝ) ≤ Q)
    (hg : ∀ i ∈ I, Measurable[r.info (closedBall (tile x i) (W))] (fun z => ‖b.primitive i z‖))
    (ha : ‖A‖ ≤ 1) (hf : ∀ᵐ z ∂μ, ∀ i ∉ I,
      A (b.basis i) = 0 ∧ A (b.primitive i z) = 0) :
    eLpNorm (fun z => A (whirl hm b.Y Z b.basis b.primitive d₀ z)) 128 μ ≤
      ENNReal.ofReal (Q^6*((N^θ)⁻¹*R/g)) := by
  refine (eLpNorm_mono_ae ?_).trans (d.local_price hm hl hr hs hd hi hg).bound
  filter_upwards [hf] with z hz
  exact (whirl_norm hm b.Y Z b.basis b.primitive d₀ z ha d.unit hz).trans (le_abs_self _)
end Critical.Tangent.FreeSum.Response
