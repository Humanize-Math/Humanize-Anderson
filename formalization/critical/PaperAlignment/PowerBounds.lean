import PaperAlignment.PowerFar
import PaperAlignment.PowerCharge
import PaperAlignment.PowerShift

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment Powers
variable (eP : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}

def PricesEven (o : Optic Z β) (t : ℝ) (n k : ℕ) (p : ℕ → UnitTorus → ℝ) (J K : ℝ) :=
  ∀ j < n, k < j → ∃ q : UnitTorus → ℝ, Integrable q ν ∧
    (∀ x, 0 ≤ q x ∧ (J < p j x → p j x^(order eP) ≤ q x)) ∧
    ∀ y, (∫ x, q x * window (slope o t (j-k)) x y) ≤ K*(stepRadius t (j-k))^4

structure BoundsEven (o : Optic Z β) (F : ℕ → Field)
    (U E p : ℕ → UnitTorus → ℝ) (t : ℝ) (n k : ℕ) (A B C R L δ : ℝ) : Prop where
  limit : 1 ≤ A
  error : 0 ≤ B
  smooth : 0 ≤ C
  first : 0 ≤ R
  cap : 1 ≤ L
  loss : 0 ≤ δ
  small : δ ≤ 1
  start : massP (order eP) (F 2) ≤ R * (Real.exp t)^4
  monotone : Monotone (fun i => massP (order eP) (F i))
  field : ∀ i x, ‖F i x‖ ≤ U i x
  extra : ∀ i x, 0 ≤ E i x
  cont : ∀ i, Continuous (E i)
  growth : ∃ d H, 0 ≤ d ∧ Real.exp (d*k+H) ≤ L ∧ Growth U E n d H
  main : ∀ i < n, ∀ x, U i x ^ (order eP) ≤ C/(stepRadius t i)^4 *
    weighted (slope o t i) x (F (i+1)) (order eP)
  price : ∀ i x, 0 ≤ p i x ∧ p i x ≤ A-1
  change : ∀ i < n, 1 ≤ i → ∀ x, ‖diff F i x‖ ≤ p i x * U i x + E i x
  tail : ∀ i < n, 1 ≤ i → surfaceEven eP (E i)^(order eP) ≤ B*allowanceEven eP (width t i) δ (massP (order eP) (F i))

theorem widthEven_geometric (t : ℝ) (i : ℕ) :
    width t (i+1)^4 ≤ ((ratioEven eP)^i)^(eP+2) * (Real.exp t)^4 := by
  rw [show ((ratioEven eP)^i)^(eP+2) = ((ratioEven eP)^(eP+2))^i by rw [←pow_mul, Nat.mul_comm i (eP+2),pow_mul]]
  have h : (1/16:ℝ)^i ≤ ((ratioEven eP)^(eP+2))^i :=
    pow_le_pow_left₀ (by norm_num) ((by norm_num : (1:ℝ)/16 ≤ 2/3).trans (ratioEven_pow eP)) i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,width_sq,stage,two_mul t,Real.exp_add,pow_succ (4:ℝ) i]
  rw [show (1/16:ℝ)^i = 1/(4^i)^2 by
    rw [show (16:ℝ) = 4^2 by norm_num,div_pow,one_pow,←pow_mul,Nat.mul_comm 2 i,pow_mul]]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 4*((Real.exp t)^4*((4:ℝ)^i)^2) := by ring
    _ ≤ 16*((Real.exp t)^4*((4:ℝ)^i)^2) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

variable {o : Optic Z β} {r H d L J R A δ K T : ℝ} {F : ℕ → Field}
  {U E p : ℕ → UnitTorus → ℝ}

namespace BoundsEven
variable {eP : ℕ}
variable (h : BoundsEven eP o F U E p t n k A B C R L δ)
local notation "T₀" => volumeFee o.ξ o.hi
local notation "D₀" => cumEven eP A B C (T₀) R L k
local notation "W₀" => Real.exp t
include h


theorem envelope_nn (i : ℕ) (x : UnitTorus) : 0 ≤ U i x :=
  (norm_nonneg _).trans (h.field _ _)

theorem tail_bound (hi : 1 ≤ i) (_hij : i ≤ j) (hj : j < n)
    (hw : width t i ≤ r) (l : ℕ) (hl : l ∈ Finset.Ico i (j+1)) :
    surfaceEven eP (E l)^(order eP) ≤ B*allowanceEven eP r δ (massP (order eP) (F (j+1))) := by
  obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hl
  have hr := (width16_decrease hl).trans hw
  refine (h.tail l (by omega) (hi.trans hl)).trans
    (mul_le_mul_of_nonneg_left ?_ h.error)
  have he := h.monotone hh.le
  unfold allowanceEven
  have hδ := h.loss
  have hs := width_pos t l
  exact add_le_add (pow_le_pow_left₀ hs.le hr _)
    (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ hs.le hr _) he) (by positivity))

theorem first_estimate (hi : 1 ≤ i) (hi' : i ≤ k+1) (hj : i < n) :
    massP (order eP) (F (i+1)) ≤ (D₀)*baseEven eP (W₀) δ 0 (massP (order eP) (F (i+1))) := by
  have ha := zero_le_one.trans h.limit
  obtain ⟨d,H,hd,hL,hg⟩ := h.growth
  have hh (x : UnitTorus) : ‖F (i+1) x‖ ≤ (p i x+1)*U i x + E i x := by
    have hl := h.change i hj hi x
    rw [diff,ContinuousMap.sub_apply] at hl
    have hn := norm_sub_norm_le (F (i+1) x) (F i x)
    linarith only [h.field i x,hl,hn]
  have hp (x : UnitTorus) : 0 ≤ p i x+1 ∧ p i x+1 ≤ A :=
    ⟨add_nonneg (h.price i x).1 zero_le_one,le_sub_iff_add_le.mp (h.price i x).2⟩
  have hw (y) : (∫ x, A^(order eP)*window (slope o t 1) x y) ≤ A^(order eP)*(T₀)*stepRadius t 1^4 := by
    have he : (fun x => window (slope o t 1) x y) = window (slope o t 1) y := by
      funext x
      unfold window
      rw [dist_comm]
    rw [integral_const_mul,he,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((window_mass o.hi).choose_spec.2 (step_pos t 1) y) (by positivity)
  have hv := hg.integratedEven eP hd (h.envelope_nn 1) h.extra h.cont le_rfl hi hj.le
    (show i-1 ≤ k by omega) hL h.cap h.limit hp hh h.smooth (slope_pos o t 1).le
    (step_pos t 1) (integrable_const (A^(order eP))) (h.main 1 (hi.trans_lt hj))
    (fun x => pow_le_pow_left₀ (hp x).1 (hp x).2 (order eP)) hw
    (h.tail_bound le_rfl hi hj (le_of_sq_le_sq (upper_width t le_rfl) (Real.exp_pos _).le))
  rw [mul_assoc (2^(order eP)*L^(order eP)*C)] at hv
  refine hv.trans (chargeEven eP h.limit h.error h.smooth (volumeFee_pos _ _).le h.first
    h.loss h.small le_rfl (massEven_nn eP _) ?_ _ _)
  rw [zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_left h.start (mul_nonneg (by positivity) (volumeFee_pos _ _).le)

theorem late_estimate (hK : 0 ≤ K) (hp : PricesEven eP o t n k p J K) (hi : k < i)
    (hj : i < n) :
    massP (order eP) (diff F i) ≤
      (D₀)*baseEven eP (width t (i-k)) δ K (massP (order eP) (F (i+1))) +
      2^(order eP)*J^(order eP)*C*(T₀)*massP (order eP) (F (i+1)) := by
  obtain ⟨d,H,hd,hL,hg⟩ := h.growth
  obtain ⟨q,hq,hq',hv⟩ := hp i hj hi
  have he (x) : 0 ≤ p i x ∧ p i x ≤ A :=
    ⟨(h.price i x).1,(h.price i x).2.trans (sub_le_self _ zero_le_one)⟩
  have ha := zero_le_one.trans h.limit
  have hr : 1 ≤ i-k := by omega
  have hl := Nat.sub_le i k
  have hu := hg.farEven eP hd (h.envelope_nn (i-k)) h.extra h.cont hr hl hj.le
    (by omega : i-(i-k) ≤ k) hL h.cap h.limit he (h.change i hj (by omega))
    h.smooth (slope_pos o t (i-k)).le (step_pos t (i-k)) hq
    (h.main _ (hl.trans_lt hj)) hq' hv (slope_pos o t i).le (step_pos t i)
    (h.main _ hj) ((window_mass o.hi).choose_spec.2 (step_pos t i))
    (h.envelope_nn i) (h.tail_bound hr hl hj le_rfl)
  rw [←add_assoc,mul_assoc (2^(order eP)*L^(order eP)*C)] at hu
  refine hu.trans (add_le_add (chargeEven eP h.limit h.error h.smooth
    (volumeFee_pos _ _).le h.first h.loss h.small hK (massEven_nn eP _) ?_ _ _) le_rfl)
  refine (mul_le_mul_of_nonneg_left (h.monotone (show i-k+1 ≤ i+1 by omega)) hK).trans
    (le_add_of_nonneg_left ?_)
  exact mul_nonneg (mul_nonneg (by positivity) (volumeFee_pos _ _).le)
    (mul_nonneg h.first (by positivity))

end BoundsEven

end Critical.Shield.Spatial.Quartic


