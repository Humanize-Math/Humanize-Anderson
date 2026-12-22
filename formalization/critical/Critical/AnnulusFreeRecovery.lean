import Critical.AnnulusFreeAdjust

/-! The first two moment errors can be estimated separately before dividing by the physical calibration. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Response
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularRecoveryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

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

variable {H : ℝ}

include d in
theorem Ready.variation_bound (hr : 0 ≤ R) :
    |b.variation|/g ≤ 2*Q^2*R := by
  have he := d.positive
  have ht := (zero_le_one.trans d.pos)
  have hq : 0 ≤ allowance N θ := le_trans (by positivity) d.room
  have hc := Finset.sum_le_sum (s:=Finset.univ) fun i _ => d.data.esmall i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hc
  have hs := (Finset.abs_sum_le_sum_abs _ _).trans
    (hc.trans (mul_le_mul_of_nonneg_right d.size (by positivity)))
  rw [d.data.covariance,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  rw [div_le_iff₀ he]
  linarith only [hs]

omit [IsProbabilityMeasure μ] in
theorem recovered_slope (hn : 64 ≤ N) (hg : 0 < g) (hd : g/4 ≤ |d₀|)
    (hs : |b.slope-d₀| ≤ g/N^6) : g/8 ≤ |b.slope| := by
  have hN : 1 ≤ N := by linarith
  have ht : 8 ≤ N^6 := le_trans (by linarith : 8 ≤ N) (le_self_pow₀ hN (by decide))
  have hh := abs_sub_abs_le_abs_sub d₀ b.slope
  rw [abs_sub_comm] at hh
  linarith only [hd,hh,hs,div_le_div_of_nonneg_left hg.le (by norm_num : (0:ℝ)<8) ht]

include d in
theorem Ready.recovered_fee (hn : 64 ≤ N) (ht : 0 < θ) (hu : θ ≤ 1/100000000)
    (hr : 0 ≤ R) (hR : R ≤ 2*H) (hd : g/4 ≤ |d₀|)
    (hs : |b.slope-d₀| ≤ g/N^6) (hv : |b.variation-m| ≤ g*H/N^6) :
    b.fee N θ R g d₀ m ≤ 153*H/N^5 := by
  have hg := d.positive
  have h₁ : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hq : 1 ≤ Q := Real.one_le_rpow h₁ (by positivity)
  have hq' := zero_le_one.trans hq
  have h₀ : (q) = Q^16 := by
    rw [← Real.rpow_mul hp.le,allowance,← Real.rpow_mul_natCast hp.le]
    congr 1; push_cast; ring
  have h₂ : Q^18 ≤ N := by
    rw [allowance,←Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_self_of_one_le h₁ (by push_cast; linarith only [hu])
  have h₃ : Q^3 ≤ N := (pow_le_pow_right₀ hq (by decide : 3 ≤ 18)).trans h₂
  have h₄ : Q^16 ≤ N := (pow_le_pow_right₀ hq (by decide : 16 ≤ 18)).trans h₂
  have hi : P ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow h₁ ht.le)
  have hs' : |(b.slope-d₀)/d₀| ≤ 4/N^6 := by
    rw [abs_div]
    refine le_trans (div_le_div₀ (by positivity) hs (by positivity) hd) ?_
    exact le_of_eq (by field_simp; ring)
  have hv' : |b.variation-m|/g ≤ H/N^6 := by
    exact (div_le_div_of_nonneg_right hv hg.le).trans_eq (by field_simp; ring)
  have hb : Q^16 * (P*R + |b.variation|/g) + 16*Q^3*R ≤ 38*N*H := by
    calc
      _ ≤ Q^16 * (1*R + 2*Q^2*R) + 16*Q^3*R := by
        gcongr; exact d.variation_bound hr
      _ = (Q^16 + 2*Q^18 + 16*Q^3)*R := by ring
      _ ≤ (N + 2*N + 16*N)*(2*H) := by gcongr
      _ = _ := by ring
  unfold fee
  rw [h₀]
  exact (add_le_add (mul_le_mul h₄ hv' (by positivity) hp.le)
    (mul_le_mul hs' hb (by positivity) (by positivity))).trans_eq (by field_simp;ring)

end Critical.Tangent.FreeSum.Response
