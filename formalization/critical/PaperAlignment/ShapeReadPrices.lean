import PaperAlignment.ShapeSegment
import Critical.OriginPrices

/-! Quadratic interpolation of the covariance supplies a single summable
majorant for all shape parameters, including cutoff secants. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Wick
open Filter Topology PAM4D FixedMass Modes TwoLoop TwoLoop.Return
open TwoLoop.Return.FinitePart
set_option maxHeartbeats 850000
variable (φ ψ : UnitTorusMollifier)
local notation "Freq" => (Fin 4 → ℤ)
local notation "mid" => segment φ ψ (1/2) (by constructor <;> norm_num)

private def combine (t a b c : ℝ) :=
  ((1-t)*(1-2*t))*a + (t*(2*t-1))*b + (4*t*(1-t))*c

private theorem comb_cov {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ε : ℝ) (k : Freq) :
    covariance (segment φ ψ t ht) ε k =
      combine t (covariance φ ε k) (covariance ψ ε k) (covariance (mid) ε k) := by
  simp only [covariance,Return.spectrum,segment_transform _ _ ht,
    segment_transform φ ψ (show (1:ℝ)/2 ∈ Set.Icc 0 1 by constructor <;> norm_num),
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,combine]
  ring

private theorem comb_abs {t a b c : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |combine t a b c| ≤ |a|+|b|+|c| := by
  obtain ⟨hl,hu⟩ := ht
  have hf (x y : ℝ) (hx : |x| ≤ 1) : |x*y| ≤ |y| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hx
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (hf _ _ ?_) (hf _ _ ?_))) (hf _ _ ?_))
  all_goals rw [abs_le]; constructor <;> nlinarith [sq_nonneg (2*t-1)]

private theorem comb_sub (t a b c x y z : ℝ) :
    combine t a b c - combine t x y z = combine t (a-x) (b-y) (c-z) := by
  unfold combine
  ring

theorem segment_envelope :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ L : ℝ in atTop, ∀ {i j : Cutoff} {h : ℝ},
      h ∈ Set.Icc (-1:ℝ) 1 → i.ε = L⁻¹ * Real.exp (-h) → j.ε = L⁻¹ →
      ∀ {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1),
      ∃ w, Envelope (segment φ ψ t ht) i j h M w ∧ (∑' k, w k) ≤ L^4*M := by
  obtain ⟨A,hA,h₁⟩ := envelope_exists φ
  obtain ⟨B,hB,h₂⟩ := envelope_exists ψ
  obtain ⟨C,hC,h₃⟩ := envelope_exists (mid)
  refine ⟨A+B+C,by linarith,?_⟩
  filter_upwards [h₁,h₂,h₃] with L ha hb hc
  intro i j h hh hi hj t ht
  obtain ⟨a,p,hu⟩ := ha hh hi hj
  obtain ⟨b,q,hv⟩ := hb hh hi hj
  obtain ⟨c,r,hw⟩ := hc hh hi hj
  refine ⟨fun k => a k + b k + c k,
    ⟨(p.regular.add q.regular).add r.regular,by linarith,?_,?_,?_,?_⟩,?_⟩
  · intro k
    rw [comb_cov φ ψ ht]
    exact ((le_abs_self _).trans (comb_abs ht)).trans
      (by rw [abs_of_nonneg (covariance_nn _ _ _),abs_of_nonneg (covariance_nn _ _ _),
        abs_of_nonneg (covariance_nn _ _ _)];exact add_le_add (add_le_add (p.first k) (q.first k)) (r.first k))
  · intro k
    rw [comb_cov φ ψ ht]
    exact ((le_abs_self _).trans (comb_abs ht)).trans
      (by rw [abs_of_nonneg (covariance_nn _ _ _),abs_of_nonneg (covariance_nn _ _ _),
        abs_of_nonneg (covariance_nn _ _ _)];exact add_le_add (add_le_add (p.second k) (q.second k)) (r.second k))
  · intro k
    rw [comb_cov φ ψ ht,comb_cov φ ψ ht,comb_sub,mul_add,mul_add]
    exact (comb_abs ht).trans (add_le_add (add_le_add (p.step k) (q.step k)) (r.step k))
  · intro k
    rw [comb_cov φ ψ ht,comb_cov φ ψ ht,comb_sub,mul_add,mul_add]
    exact (comb_abs ht).trans (add_le_add (add_le_add (p.uniform k) (q.uniform k)) (r.uniform k))
  rw [Summable.tsum_add (p.regular.add q.regular) r.regular,p.regular.tsum_add q.regular,mul_add,mul_add]
  exact add_le_add (add_le_add hu hv) hw

end Critical.Trajectory.FirstContact.Outer.Wick
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


open Trajectory.FirstContact.Outer MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {i j : Cutoff} {h : ℝ}
local notation "μ" => (P : Measure Ω)

theorem segment_prices (φ ψ : UnitTorusMollifier) :
    ∀ᶠ N in atTop, ∀ {L : ℝ}, N ≤ L → ∀ {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1),
      Prices (FinitePart.segment φ ψ t ht) (Real.exp (-L)) (root N) := by
  obtain ⟨M,_,hm⟩ := Wick.segment_envelope φ ψ
  obtain ⟨K,hK⟩ := eventually_atTop.mp hm
  filter_upwards [eventually_gt_atTop (2:ℝ),eventually_gt_atTop (4*max φ.radius ψ.radius),
    eventually_ge_atTop K,grows.eventually (eventually_ge_atTop (15*(2+M)*M^2))]
    with N hn hx hk ht
  intro L hL t hs
  have he : N ≤ (Real.exp (-L))⁻¹ := by
    rw [Real.exp_neg,inv_inv]
    linarith only [hL,Real.add_one_le_exp L]
  refine ⟨Real.exp_pos _,hn.trans_le he,hx.trans_le he,M,ht,?_⟩
  intro i j h hh hi hj
  exact hK _ (hk.trans he) hh (by simpa only [inv_inv] using hi)
    (by simpa only [inv_inv] using hj) hs


end Critical.Tangent.Origin
