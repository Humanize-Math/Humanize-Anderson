import Critical.AlarmFluxCell
import Critical.JointOffCharge

/-! A marked reading is charged at the same endpoint radius as an
ordinary reading. Integration uses the deterministic bound only
on the small set where a pointwise threshold fails. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {C D J L q : ℝ} {Y : Z → ℝ} {k : ℕ}

def inflate (h : Increment.Marked μ Y L q C k) (hc : 0 ≤ C) (hcd : C ≤ D)
    (hl : 1 ≤ L) (hq : 0 < q) : Increment.Marked μ Y L q D k where
  I := h.I
  C := h.C
  colors := h.colors
  cells := h.cells
  colour := h.colour
  palette := h.palette.trans (mul_le_mul_of_nonneg_right hcd (zero_le_one.trans (Increment.one_count _)))
  Y := h.Y
  measurable := h.measurable
  independent := h.independent
  M := h.M
  pos := h.pos
  scale := h.scale.trans (mul_le_mul_of_nonneg_right hcd
    (add_nonneg (Increment.small_nonneg hl _) (sq_nonneg _)))
  moments i p hp := (h.moments i p hp).trans (ENNReal.ofReal_le_ofReal
    (add_le_add_right (mul_le_mul_of_nonneg_right hcd (Increment.small_nonneg hl _)) _))
  w := h.w
  positive := h.positive
  size := h.size.trans hcd
  squares := h.squares.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hcd (sq_nonneg _)) 2)
  localize := h.localize.mono fun _ hh =>
    hh.trans (mul_le_mul_of_nonneg_right hcd (by positivity))

theorem marked_pos (hc : 0 < C) (hj : 0 < J) : 0 < Increment.marked C J := by
  unfold Increment.marked Increment.varianceRoot
  positivity

theorem charge (hc : 0 < C) (hj : 0 < J) :
    ∀ᶠ L : ℝ in atTop, ∀ {q : ℝ}, 0 < q → 1+|Real.log q| ≤ C*(1+Real.log L) →
      ∀ {X : Z → ℝ}, Increment.Marked μ X L q C 8 →
      μ.real {z | price (Increment.marked C J) L q < |X z|} ≤ 4*Real.exp (-(J*L)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), poly_budget (C^5) 4] with L hL hp
  intro q hq hlog X a
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hl' : 1+Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL₀]
  have hcount : C*Increment.count q ≤ Real.exp L := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1+|Real.log q|)
        (hlog.trans (mul_le_mul_of_nonneg_left hl' hc.le)) 4)
      hc.le).trans (le_trans ?_ hp)
    exact le_of_eq (by ring)
  simpa only [price,nonlinearIncrementThreshold,one_pow,one_mul,mul_one,Real.log_one,
    abs_zero,add_zero,Increment.fee,Increment.count,Increment.small] using a.tail hc hj hL hq hcount

def arcFactor (C J : ℝ) := 16*Increment.marked C (J+2*C+1)+1

theorem arcFactor_pos (hC : 0 < C) (hj : 0 ≤ J) : 0 < arcFactor C J := by
  have := marked_pos hC (show 0 < J+2*C+1 by positivity)
  unfold arcFactor
  positivity

theorem arc_charge (hC : 0 < C) (hj : 0 ≤ J) :
    ∀ᶠ L : ℝ in atTop, ∀ {a b R : ℝ}, a ≤ b → b-a ≤ 1 → 0 < R →
    1+|Real.log (Real.exp b/R)| ≤ (C/2)*(1+Real.log L) →
    ∀ {X Y : ℝ → Z → ℝ} (_u : Moment a b X) (_v : Moment a b Y),
      (∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun s => X s z) (Y t z) t) →
      (∀ t ∈ Icc a b, ∀ z, |centeredKernelStatistic μ (Y t) z| ≤ C/(Real.exp t/R)^2) →
      (∀ t ∈ Icc a b, Nonempty (Increment.Marked μ (centeredKernelStatistic μ (Y t)) L (Real.exp t/R) C 8)) →
      μ.real {z | price (arcFactor C J) L (Real.exp b/R) <
        |centeredKernelStatistic μ (X b) z - centeredKernelStatistic μ (X a) z|} ≤
          Real.exp (-(J*L)) := by
  let J' := J+2*C+1
  have hj' : 0 < J' := by unfold J'; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),poly_budget (4*C) 1,
    charge (μ := μ) hC hj'] with L hl hp hcolor
  intro a b R hab hd hr hh X Y u v hderiv hsize hcell
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have hlog (s : ℝ) (hs : s ∈ Icc a b) :
      1+|Real.log (Real.exp s/R)| ≤ C*(1+Real.log L) := by
    refine (radius_log hr hs.2 (by linarith only [hs.1,hd])).trans ?_
    linarith only [hh]
  let M := C*Real.exp (2*C*L)
  let A := Increment.marked C J'
  have ha : 0 < A := marked_pos hC hj'
  have hm : 0 ≤ M := by unfold M; positivity
  have hq : 0 < Real.exp b/R := by positivity
  have ht := price_nonneg (L := L) (show 0 ≤ 16*A by positivity) hq
  have hb (s : ℝ) (hs : s ∈ Icc a b) (z : Z) : |centeredKernelStatistic μ (Y s) z| ≤ M := by
    refine (hsize s hs z).trans ?_
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (OffBall.log_cost hC.le hl (by positivity) (hlog s hs)) hC.le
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

end Critical.Shield.Alarm.OffBall.Source.Mark


