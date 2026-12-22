import Critical.JointOffPrice

/-! Charges for the transfer through a partial arc. A fixed increase
in the desired exponential rate absorbs the deterministic cost and
the extra 1/L of error used in the time integration. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000



variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {C D J L q R a b x : ℝ} {Y : Z → ℝ} {k : ℕ}

theorem log_cost (hC : 0 ≤ C) (hL : 1 ≤ L) (hq : 0 < q)
    (hl : 1+|Real.log q| ≤ C*(1+Real.log L)) : 1/q^2 ≤ Real.exp (2*C*L) := by
  have hh := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL)
  have he := mul_le_mul_of_nonneg_left hh hC
  rw [← Real.exp_log (by positivity : 0 < 1/q^2),Real.exp_le_exp,
    Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_pow]
  push_cast
  linarith only [he,hl,neg_le_abs (Real.log q)]

def arcFactor (C J : ℝ) := 16*Colored.coeff C (J+2*C+1)+1

theorem arcFactor_pos (hC : 0 < C) (hj : 0 ≤ J) : 0 < arcFactor C J := by
  have := Colored.coeff_pos hC (show 0 < J+2*C+1 by positivity)
  unfold arcFactor
  positivity

theorem arc_charge (hC : 0 < C) (hj : 0 ≤ J) :
    ∀ᶠ L : ℝ in atTop, ∀ {a b R : ℝ}, a ≤ b → b-a ≤ 1 → 0 < R →
    1+|Real.log (Real.exp b/R)| ≤ (C/2)*(1+Real.log L) →
    ∀ {X Y : ℝ → Z → ℝ} (_u : Moment a b X) (_v : Moment a b Y),
      (∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun s => X s z) (Y t z) t) →
      (∀ t ∈ Icc a b, ∀ z, |centeredKernelStatistic μ (Y t) z| ≤ C/(Real.exp t/R)^2) →
      (∀ t ∈ Icc a b, Nonempty (Colored μ L (Real.exp t/R) C 8
        (centeredKernelStatistic μ (Y t)))) →
      μ.real {z | price (arcFactor C J) L (Real.exp b/R) <
        |centeredKernelStatistic μ (X b) z - centeredKernelStatistic μ (X a) z|} ≤
          Real.exp (-(J*L)) := by
  let J' := J+2*C+1
  have hj' : 0 < J' := by unfold J'; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),poly_budget (4*C) 1,
    Colored.bound (μ := μ) hC hj' 8] with L hl hp hcolor
  intro a b R hab hd hr hh X Y u v hderiv hsize hcell
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have hlog (s : ℝ) (hs : s ∈ Icc a b) :
      1+|Real.log (Real.exp s/R)| ≤ C*(1+Real.log L) := by
    refine (radius_log hr hs.2 (by linarith only [hs.1,hd])).trans ?_
    linarith only [hh]
  let M := C*Real.exp (2*C*L)
  let A := Colored.coeff C J'
  have ha : 0 < A := Colored.coeff_pos hC hj'
  have hm : 0 ≤ M := by unfold M; positivity
  have hq : 0 < Real.exp b/R := by positivity
  have ht := price_nonneg (L := L) (show 0 ≤ 16*A by positivity) hq
  have hb (s : ℝ) (hs : s ∈ Icc a b) (z : Z) : |centeredKernelStatistic μ (Y s) z| ≤ M := by
    refine (hsize s hs z).trans ?_
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (log_cost hC.le hl (by positivity) (hlog s hs)) hC.le
  have htail (s : ℝ) (hs : s ∈ Icc a b) :
      μ.real {z | price (16*A) L (Real.exp b/R) < |centeredKernelStatistic μ (Y s) z|} ≤
        4*Real.exp (-(J'*L)) := by
    have hu := price_at_end (L := L) ha.le hr hs.2 (by linarith only [hd,hs.1])
    refine (measureReal_mono ?_).trans (hcolor (by positivity) (hlog s hs)
      (Classical.choice (hcell s hs)))
    exact fun _ hz => lt_of_le_of_lt hu hz
  have h := u.centered_transfer μ v hab hderiv (by positivity) (one_div_pos.mpr hl') hm ht hb htail
  refine (measureReal_mono ?_).trans (h.trans ?_)
  · intro z hz
    exact lt_of_le_of_lt ((add_le_add (mul_le_of_le_one_left ht hd) (price_floor hl hq)).trans
      (price_sum (16*A) 1 L (Real.exp b/R)).le) hz
  · rw [pow_one] at hp
    have h₁ := mul_le_of_le_one_left (show 0 ≤ 4*C*L by positivity) hd
    calc
      _ = ((b-a)*(4*C*L)) * Real.exp (2*C*L) * Real.exp (-(J'*L)) := by
        unfold M
        field_simp
        ring
      _ ≤ Real.exp L * Real.exp (2*C*L) * Real.exp (-(J'*L)) := by
        gcongr
        exact h₁.trans hp
      _ = _ := by
        rw [← Real.exp_add,← Real.exp_add]
        unfold J'
        congr 1
        ring

end Critical.Shield.Alarm.OffBall
