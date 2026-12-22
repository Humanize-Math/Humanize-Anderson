import PaperAlignment.PowerBounds

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenEndFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment Powers
variable {eP : ℕ} {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {o : Optic Z β} {H d L J R A δ K T : ℝ} {F : ℕ → Field}
  {U E p : ℕ → UnitTorus → ℝ}

namespace BoundsEven
variable (h : BoundsEven eP o F U E p t n k A B C R L δ)
local notation "T₀" => volumeFee o.ξ o.hi
local notation "D₀" => cumEven eP A B C (T₀) R L k
local notation "W₀" => Real.exp t
include h


theorem scale_nn : 0 ≤ D₀ :=
  cumEven_nn eP _ _ _ h.error h.smooth (volumeFee_pos _ _).le h.first

theorem scale_first : R ≤ D₀ := by
  have ha := one_le_pow₀ h.limit (n:=(order eP))
  have hl := one_le_pow₀ (one_le_mul_of_one_le_of_one_le h.cap
    (by simp : (1:ℝ) ≤ k+1)) (n:=(order eP))
  have hA := zero_le_one.trans h.limit
  have hv := (volumeFee_pos o.ξ o.hi).le
  have hc : 0 ≤ 2*B+C*T₀*R+C :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) h.error)
      (mul_nonneg (mul_nonneg h.smooth hv) h.first)) h.smooth
  conv_lhs => rw [←one_mul R,←mul_one (1*R)]
  exact mul_le_mul (mul_le_mul
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ha) (le_add_of_nonneg_left hc)
    h.first (by positivity)) hl zero_le_one
    (feeEven_nn eP A h.error h.smooth hv h.first)

theorem early_mass (hi : i ≤ k+2) (hj : i ≤ n)
    (hd : (D₀)*δ^(order eP) ≤ 1/2) :
    massP (order eP) (F i) ≤ 2*(D₀)*W₀^4 := by
  have hn := h.scale_nn
  by_cases hh : i ≤ 2
  · have hm : R ≤ 2*D₀ := by linarith only [hn,h.scale_first]
    exact (h.monotone hh).trans (h.start.trans (mul_le_mul_of_nonneg_right hm (by positivity)))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have hs := h.first_estimate (i:=j) (by omega) (by omega) hj
  rw [baseEven,add_zero] at hs
  have h₁ := mul_le_mul_of_nonneg_right hd (massEven_nn eP (F (j+1)))
  linarith only [hs,h₁]


def initialEven (eP : ℕ) (D w : ℝ) := 2*D*w^4/startEven eP^(eP+2)

omit h in
theorem initialEven_eq (eP : ℕ) (D w : ℝ) : startEven eP^(eP+2)*initialEven eP D w = 2*D*w^4 := by
  have hp := startEven_pos eP
  unfold initialEven
  field_simp

theorem propagation (hK : 0 ≤ K) (hp : PricesEven eP o t n k p J K)
    (hs : (D₀)*(δ^(order eP)+K) + 2^(order eP)*J^(order eP)*C*(T₀) ≤ ε^(eP+2))
    (hi : k+1+i < n) :
    massP (order eP) (diff F (k+1+i)) ≤
      (startEven eP*ratioEven eP^i)^(eP+2) * initialEven eP (D₀) (W₀) +
      ε^(eP+2) * massP (order eP) (F (k+1+i+1)) := by
  refine (h.late_estimate hK hp (by omega) hi).trans ?_
  rw [show k+1+i-k=i+1 by omega,baseEven,mul_add,add_assoc,←mul_assoc (D₀) (δ^(order eP)+K),←add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hs (massEven_nn eP _))
  have hd := h.scale_nn
  refine (mul_le_mul_of_nonneg_left (widthEven_geometric eP t i) hd).trans ?_
  have hrp := ratioEven_pos eP
  rw [mul_pow (startEven eP), mul_right_comm (startEven eP^(eP+2)),initialEven_eq]
  linarith only [show 0 ≤ D₀*((ratioEven eP)^i)^(eP+2)*W₀^4 by positivity]


omit h in
theorem finishEven {hG : matrixCube G (1/8)} {v : UV}
    (h : BoundsEven eP o (reads hG v t) U E p t n k A B C R L δ)
    (hK : 0 ≤ K) (hp : PricesEven eP o t n k p J K)
    (hs : (D₀)*(δ^(order eP)+K) + 2^(order eP)*J^(order eP)*C*(T₀) ≤ ε^(eP+2))
    (hε : 0 ≤ ε) (he : ε ≤ startEven eP) (hr : damping eP*(Real.exp t)^2 ≤ ε) :
    massP (order eP) (reads hG v t n) ≤
      6 * initialEven eP (D₀) (W₀) * Real.exp ((2*gainCost eP)*n*ε) := by
  have hd := h.scale_nn
  have ht := (volumeFee_pos o.ξ o.hi).le
  have hc := h.smooth
  have hJ := (order_even eP).pow_nonneg J
  have hg₀ := gainCost_pos eP
  have hh₀ := (startEven_small eP).1
  have hs₀ := startEven_pos eP
  have hsmall : startEven eP^(eP+2) ≤ 1/2 := by
    have hb : startEven eP ≤ 1 := by linarith only [hh₀]
    rw [pow_succ]
    exact (mul_le_of_le_one_left hs₀.le (pow_le_one₀ hs₀.le hb)).trans (by linarith only [hh₀])
  have hu : (D₀)*δ^(order eP) ≤ 1/2 := calc
    _ ≤ (D₀)*(δ^(order eP)+K) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK) hd
    _ ≤ _ := le_add_of_nonneg_right (by positivity)
    _ ≤ _ := hs
    _ ≤ startEven eP^(eP+2) := pow_le_pow_left₀ hε he _
    _ ≤ _ := hsmall
  have hi : 0 ≤ initialEven eP (D₀) (W₀) := by
    have := startEven_pos eP
    unfold initialEven
    positivity
  by_cases hn : n ≤ k+2
  · have hh := h.early_mass hn le_rfl hu
    rw [← initialEven_eq eP] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_right ?_ hi).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_exp_iff.mpr (by positivity))))
    linarith only [hsmall]
  have hn' : k+1+1 ≤ n := by omega
  have hh := h.early_mass (by omega) hn' hu
  rw [← initialEven_eq eP] at hh
  have hg := shifted_balanceEven eP (k:=k+1) (n:=n-(k+1)) hG v hε he hr hi hh
    (fun i hin => h.propagation hK hp hs (by omega : k+1+i < n))
  rw [Nat.add_sub_of_le (by omega : k+1 ≤ n)] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  gcongr
  omega

end BoundsEven

end Critical.Shield.Spatial.Quartic


