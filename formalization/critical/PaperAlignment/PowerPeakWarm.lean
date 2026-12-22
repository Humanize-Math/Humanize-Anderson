import Critical.AlarmTransportShift
import PaperAlignment.PowerMicroKernel

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Board.Green
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem vector_difference (f : ℕ → UnitTorusL2) {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C) {u : ℝ} (hu : 0 ≤ u)
    {d : ℝ} (hd : 0 < d) (he : d ≤ 1)
    (h : ∀ i, ‖(f (i+2)-f (i+1)) - (f (i+1)-f i)‖ ≤ u*d^2) :
    ‖f 1 - f 0‖ ≤ (2*C+4*u)*d := by
  let g (i : ℕ) := f (i+1)-f i
  have hh (i : ℕ) : ‖g 0 - g i‖ ≤ (i:ℝ)*(u*d^2) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ : ‖g i - g (i+1)‖ ≤ u*d^2 := by rw [norm_sub_rev]; exact h i
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (g i) _).trans (add_le_add ih h₁)
  have hc (i : ℕ) : ‖(i:ℝ) • g 0 - (f i-f 0)‖ ≤ (i:ℝ)^2*(u*d^2) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,
        show ((i:ℝ)+1) • g 0 - (f (i+1)-f 0) =
          ((i:ℝ) • g 0-(f i-f 0)) + (g 0-g i) by rw [add_smul,one_smul]; unfold g; abel]
      refine (norm_add_le _ _).trans ((add_le_add ih (hh i)).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [Nat.cast_nonneg (α := ℝ) i])
        (by positivity)
  let n := ⌈d⁻¹⌉₊
  have hn : 1 ≤ (n:ℝ)*d := by
    rw [← div_le_iff₀ hd,one_div]
    exact Nat.le_ceil _
  have hn' : (n:ℝ)*d ≤ 2 := by
    have hc' : (n:ℝ) < d⁻¹+1 := Nat.ceil_lt_add_one (by positivity)
    have hw := (mul_lt_mul_of_pos_right hc' hd).le
    rw [add_mul,inv_mul_cancel₀ hd.ne',one_mul] at hw
    linarith only [hw,he]
  have hi : ‖(n:ℝ) • g 0‖ ≤ 4*u+2*C := by
    have hn0 : ‖(n:ℝ) • g 0‖ ≤ ‖(n:ℝ) • g 0-(f n-f 0)‖ + ‖f n-f 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((n:ℝ) • g 0-(f n-f 0)) (f n-f 0)
    refine hn0.trans
      (add_le_add ((hc n).trans ?_) ((norm_sub_le _ _).trans ?_))
    · have hp := pow_le_pow_left₀ (by positivity) hn' 2
      linarith only [mul_le_mul_of_nonneg_right hp hu]
    · linarith only [hf n,hf 0]
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hi
  change ‖g 0‖ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hn (norm_nonneg (g 0)),mul_le_mul_of_nonneg_right hi hd.le]

theorem warm_difference {t : ℝ} (ht : 0 < t) (x y : UnitTorus)
    (hy : ‖y‖/Real.sqrt t ≤ 1) :
    let P := physicalHeatVector (L:=1) ht
    ‖P (x-y) + P (x+y) - (2:ℂ) • P x‖ ≤
      (960*(‖y‖/Real.sqrt t)^2) * ‖physicalHeatVector (L:=1) (show 0 < 4*t by positivity) x‖ := by
  intro P
  have h₄ : 0 < 4*t := by positivity
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (P (x-y) + P (x+y)) ((2:ℂ) • P x),
    Lp.coeFn_add (P (x-y)) (P (x+y)),Lp.coeFn_smul (2:ℂ) (P x),
    eventuallyEq_physicalHeatVector ht (x-y),eventuallyEq_physicalHeatVector ht (x+y),
    eventuallyEq_physicalHeatVector ht x,eventuallyEq_physicalHeatVector h₄ x]
    with z h₁ h₂ h₃ h₄' h₅ h₆ h₇
  rw [h₁,Pi.sub_apply,h₂,Pi.add_apply,h₃,Pi.smul_apply,smul_eq_mul]
  unfold P
  rw [h₄',h₅,h₆,h₇,torusHeatKernel,torusHeatKernel,torusHeatKernel,torusHeatKernel,
    ← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ compactTorusHeat4 1 (4*t) (x-z) from periodHeat4Real_nonneg _ _ _),
    show x-y-z = x-z-y by abel,show x+y-z = x-z+y by abel]
  exact second_difference ht _ _ hy
theorem warm_lipschitz {t K : ℝ} (ht : 0 < t)
    (hK : ∀ x : UnitTorus, ‖physicalHeatVector (L:=1) ht x‖ ≤ K)
    (hK' : ∀ x : UnitTorus, ‖physicalHeatVector (L:=1) (show 0 < 4*t by positivity) x‖ ≤ K)
    (x y : UnitTorus) (hy : dist x y / Real.sqrt t ≤ 1) :
    ‖physicalHeatVector (L:=1) ht x - physicalHeatVector (L:=1) ht y‖ ≤
      3842*K*(dist x y/Real.sqrt t) := by
  have hp := (norm_nonneg _).trans (hK x)
  by_cases hz : x = y
  · simp [hz]
  let v := x-y
  have hv : dist x y = ‖v‖ := dist_eq_norm _ _
  rw [hv] at hy ⊢
  let f := fun i : ℕ => physicalHeatVector (L:=1) ht (y+i • v)
  have he := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) (Real.sqrt_pos.mpr ht)
  have h : ‖f 1 - f 0‖ ≤ (2*K+4*(960*K))*(‖v‖/Real.sqrt t) := by
    refine vector_difference f (fun _ => hK _) (by positivity) he hy ?_
    intro i
    have hh := warm_difference ht (y+(i+1) • v) v hy
    dsimp only at hh
    rw [succ_nsmul,←add_assoc,add_sub_cancel_right] at hh
    have he' : (f (i+2)-f (i+1)) - (f (i+1)-f i) = f i+f (i+2)-(2:ℂ) • f (i+1) := by
      rw [two_smul ℂ]
      abel
    rw [he']
    unfold f
    rw [show y+(i+2) • v = y+i • v + v + v by rw [succ_nsmul,succ_nsmul]; abel,
      show y+(i+1) • v = y+i • v+v by rw [succ_nsmul];abel]
    exact hh.trans ((mul_le_mul_of_nonneg_left (hK' _) (by positivity)).trans_eq (by ring))
  simpa only [f,v,one_smul,zero_smul,add_zero,add_sub_cancel,add_sub_cancel_right,
    show 2*K+4*(960*K)=3842*K by ring,add_comm y (x-y),sub_add_cancel] using h
end Critical.Shield.Method.Vary.Gauge.Room
end
