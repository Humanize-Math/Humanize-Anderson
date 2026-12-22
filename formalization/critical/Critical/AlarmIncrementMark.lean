import Critical.AlarmIncrement

/-! The marked case, including a bounded initial piece when the
coarse radius is at most the cutoff. The noise scale condition
reduces to M = K / √L for ordinary interior pieces. -/
noncomputable section
namespace Critical.Shield.Alarm.Increment
open FixedMass MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {X : Z → ℝ} {K L r J : ℝ} {p : ℕ}

structure Marked (μ : Measure Z) (X : Z → ℝ) (L r K : ℝ) (p : ℕ) where
  I : Type
  C : Type
  [colors : Fintype C]
  [cells : Fintype I]
  colour : I → C
  palette : (Fintype.card C:ℝ) ≤ K*count r
  Y : I → Z → ℝ
  measurable : ∀ i, Measurable (Y i)
  independent : ∀ c, iIndepFun (fun i : {i // colour i = c} => Y i.1) μ
  M : ℝ
  pos : 0 < M
  scale : M*r^2*Real.sqrt L ≤ K*(small L p + r^2)
  moments : ∀ i (k : ℕ), 0 < k →
    eLpNorm (Y i) k μ ≤ ENNReal.ofReal (K*small L p+M*Real.sqrt k)
  w : I → ℝ
  positive : ∀ i, 0 < w i
  size : (∑ i, |w i|) ≤ K
  squares : (∑ i, w i^2) ≤ (K*r^2)^2
  localize : ∀ᵐ z ∂μ, |X z-∑ i, w i*(Y i z-∫ t, Y i t ∂μ)| ≤ K*r^3

def varianceRoot := Real.sqrt (2*(rareMarkedCellVariance 1:ℝ))

def marked (K J : ℝ) :=
  8*K^2 + K^3*varianceRoot*Real.sqrt (J+1) + K

theorem marked_nn (hk : 0 < K) (hj : 0 < J) : 0 ≤ marked K J := by
  unfold marked varianceRoot
  positivity

private theorem threshold {D M S : ℝ}
    (hk : 0 < K) (hj : 0 < J) (hl : 1 ≤ L) (hr : 0 < r)
    (hm : 0 < M) (hd : D ≤ K*count r) (hs : S ≤ K)
    (he : M*r^2*Real.sqrt L ≤ K*(small L p+r^2)) :
    8*(K*small L p)*S + D*(M*varianceRoot*(K*r^2)*Real.sqrt ((J+1)*L)) +
      K*r^3 ≤ fee (marked K J) L r p := by
  let R := small L p + r^2
  have hL : 0 < L := zero_lt_one.trans_le hl
  have h₀ := small_nonneg hl p
  have hR : 0 ≤ R := add_nonneg h₀ (sq_nonneg _)
  have hc := one_count r
  have hcp := zero_le_one.trans hc
  have hV : 0 ≤ varianceRoot := Real.sqrt_nonneg _
  have h₁ : 8*(K*small L p)*S ≤ 8*K^2*(count r * R) := by
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    have ht : small L p ≤ count r*R := (le_add_of_nonneg_right
      (sq_nonneg r)).trans (le_mul_of_one_le_left hR hc)
    exact (le_of_eq (by ring : 8*(K*small L p)*K = 8*K^2*small L p)).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
  have h₂ : D*(M*varianceRoot*(K*r^2)*Real.sqrt ((J+1)*L)) ≤
      K^3*varianceRoot*Real.sqrt (J+1)*(count r*R) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ J+1)]
    refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
    have hh := mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ K^2*count r*varianceRoot*Real.sqrt (J+1))
    unfold R
    linarith only [hh]
  refine (add_le_add (add_le_add h₁ h₂) le_rfl).trans ?_
  rw [← add_mul,fee,marked,mul_add _ (count r*_) (r^3)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk.le)
    (mul_nonneg hcp hR)) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (by positivity)) (by positivity))

theorem Marked.tail (a : Marked μ X L r K p) (hk : 0 < K) (hj : 0 < J)
    (hl : 1 ≤ L) (hr : 0 < r) (hc : K*count r ≤ Real.exp L) :
    μ.real {z | fee (marked K J) L r p < |X z|} ≤ 4*Real.exp (-(J*L)) := by
  letI := a.colors
  letI := a.cells
  have hL := zero_lt_one.trans_le hl
  have hs := small_nonneg hl p
  have ht := rare_marked_approx_cells_tail_of_colour a.colour a.Y a.Y a.measurable
    a.independent (mul_nonneg hk.le hs) a.pos (le_refl 0) (mul_pos hk (sq_pos_of_pos hr))
    (show 0 ≤ (J+1)*L by positivity) a.moments (fun _ => rfl)
    (fun _ => .of_forall fun _ => by rw [sub_self,abs_zero])
    a.w a.positive a.squares
  rw [add_zero] at ht
  refine le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_))
    (ht.trans ?_)
  · filter_upwards [a.localize] with z hz hz'
    have h := threshold hk hj hl hr a.pos a.palette a.size a.scale
    have hu := abs_sub_abs_le_abs_sub (X z) (∑ i, a.w i*(a.Y i z-∫ t, a.Y i t ∂μ))
    change fee (marked K J) L r p < |X z| at hz'
    change 8*(K*small L p)*_ + (Fintype.card a.C:ℝ) *
      (a.M*varianceRoot*(K*r^2)*Real.sqrt ((J+1)*L)) < _
    linarith only [h,hz',hu,hz]
  · have hh := a.palette.trans hc
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (by norm_num : (0:ℝ) ≤ 2)) (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc,← Real.exp_add,show L + -((J+1)*L) = -(J*L) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)

end Critical.Shield.Alarm.Increment

