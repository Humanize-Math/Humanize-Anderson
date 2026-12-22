import Critical.AlarmMaskBall
import Critical.TangentFourthTail

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockSchurFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

variable (b : Seed.Cover w)

theorem bilinear (h : Tail w κ A M) (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (u v : H) :
    2 * ‖⟪M u,v⟫_ℂ‖ ≤ A*packing κ*(‖u‖^2+‖v‖^2) := by
  obtain ⟨b⟩ := Seed.cover hw
  let e (i j : Fin b.n) := Real.exp (-κ*(dist (b.center i) (b.center j)/w))
  let p (f : H) (i j : Fin b.n) := A * e i j * ‖slice b i f‖^2
  have ha := h.positive
  have hc (f : H) : (∑ i, ∑ j, p f i j) ≤ A*packing κ*‖f‖^2 := by
    rw [← slice_squares b f,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold p e
    rw [← Finset.sum_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (decay_sum b hw hu hk _) ha) (sq_nonneg _)
  have he : ⟪M u,v⟫_ℂ = ∑ i, ∑ j, ⟪M (slice b i u),slice b j v⟫_ℂ := by
    simp_rw [← inner_sum,slice_sum,← sum_inner,← map_sum,slice_sum]
  rw [he,mul_add (A*packing κ)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_trans ?_ (add_le_add (hc u) (hc v)))
  rw [Finset.sum_comm (f := fun i j => p v i j),Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left
    (h.bound (slice_inside b i u) (slice_inside b j v)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold p e
  rw [dist_comm (b.center j)]
  linarith only [mul_nonneg (show 0 ≤ A*Real.exp (-κ*(dist (b.center i) (b.center j)/w))
    by positivity) (sq_nonneg (‖slice b i u‖-‖slice b j v‖))]

theorem pack_nn (κ : ℝ) : 0 ≤ packing κ := tsum_nonneg fun _ => by unfold shell; positivity

theorem Tail.norm (h : Tail w κ A M) (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ) :
    ‖M‖ ≤ A*packing κ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h.positive (pack_nn _)) fun u => ?_
  rcases (norm_nonneg u).eq_or_lt with he|hs
  · rw [norm_eq_zero.mp he.symm,map_zero,norm_zero,mul_zero]
  rcases (norm_nonneg (M u)).eq_or_lt with he|ht
  · rw [← he]; exact mul_nonneg (mul_nonneg h.positive (pack_nn _)) hs.le
  let r := ‖u‖/‖M u‖
  have hr : ‖(r:ℂ)‖ = r := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by unfold r; positivity)]
  have he : r*‖M u‖ = ‖u‖ := div_mul_cancel₀ _ ht.ne'
  have hi := bilinear h hw hu hk u ((r:ℂ) • M u)
  have hx : ‖⟪M u,M u⟫_ℂ‖ = ‖M u‖^2 := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow]
    simp
  rw [norm_smul,hr,he,inner_smul_right,norm_mul,hr,hx,
    sq ‖M u‖,← mul_assoc r,he] at hi
  apply le_of_mul_le_mul_left _ hs
  linarith only [hi]

def bracketList : List I → Op → Op
  | [], M => M
  | d :: ds, M => bracketList ds (Modulation.bracket (shift d) M)

theorem bracket_bound (hk : 0 < κ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w A : ℝ} {M : Op}, 0 < w → w ≤ 1 →
      Tail w κ A M → ∀ ds : List I, ds.length ≤ n →
      ‖bracketList ds M‖ ≤ C*A*w^ds.length*tariff ds := by
  induction n generalizing κ with
  | zero =>
    refine ⟨packing κ,pack_nn _,?_⟩
    intro w A M hw hu h ds hn
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)]
    simpa [bracketList,tariff,mul_comm A] using h.norm hw hu hk
  | succ n ih =>
    obtain ⟨B,hB,hb⟩ := ih (half_pos hk)
    refine ⟨max (packing κ) (B*(2+2/κ)),le_trans (pack_nn _) (le_max_left _ _),?_⟩
    intro w A M hw hu h ds hn
    have ha := h.positive
    cases ds with
    | nil =>
      simp only [bracketList,List.length_nil,pow_zero,tariff,List.map_nil,List.prod_nil,mul_one]
      rw [mul_comm _ A]
      exact (h.norm hw hu hk).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    | cons d ds =>
      have hd := cost_nonneg d
      have ht := tariff_nonneg ds
      refine (hb hw hu (h.next hw hk d) ds (Nat.le_of_succ_le_succ hn)).trans ?_
      rw [List.length_cons,pow_succ,show tariff (d::ds) = cost d*tariff ds from rfl]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
        (by positivity)) (by positivity))
      ring

end Critical.Trajectory.FirstContact.Outer.Block

