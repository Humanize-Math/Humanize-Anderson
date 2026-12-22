import PaperAlignment.PowerFront
import PaperAlignment.PowerSlope

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenCycleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}





def fadeEven (l : ℕ) := ratioEven eP^l

theorem fadeEven_nn (l : ℕ) : 0 ≤ fadeEven eP l := pow_nonneg (ratioEven_pos eP).le _

theorem fadeEven_sum (n : ℕ) : ∑ i ∈ Finset.range n, fadeEven eP i ≤ allowanceWidth eP := by
  have hh := rampEven_sum eP 0 n
  unfold rampEven at hh
  simp only [zero_add,mul_zero,←Finset.mul_sum] at hh
  rw [mul_comm (allowanceWidth eP)] at hh
  exact le_of_mul_le_mul_left hh (startEven_pos eP)

theorem widthEven_short (t : ℝ) (i l : ℕ) :
    width t (i+l)^4 ≤ 16 * Real.exp t ^4 * fadeEven eP l ^ (order eP) := by
  have hw := width_le t i
  have hh : width t (i+l)^4 = width t i ^4 * ((1/4:ℝ)^2)^l := by
    have := congrArg (fun r : ℝ => r^2) (width16_ratio t i l)
    rw [pow_right_comm (1/4:ℝ) 2 l]
    simpa only [mul_pow,←pow_mul] using this
  rw [hh]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact (pow_le_pow_left₀ (width_pos _ _).le hw 4).trans_eq (by ring)
  · unfold fadeEven
    rw [pow_right_comm (ratioEven eP) l (order eP),order, Nat.mul_comm 2 (eP+2),pow_mul]
    exact pow_le_pow_left₀ (by norm_num)
      (pow_le_pow_left₀ (by norm_num) ((by norm_num : (1:ℝ)/4 ≤ 2/3).trans (ratioEven_pow eP)) 2) _

theorem widthEven_local (t : ℝ) (i l : ℕ) (h : width t i ^2 ≤ 64*τ) :
    width t (i+l)^2 ≤ 64*τ*fadeEven eP l := by
  have ht := (sq_nonneg _).trans h
  have hr : 1/4 ≤ ratioEven eP :=
    (by norm_num : (1:ℝ)/4 ≤ 2/3).trans ((ratioEven_pow eP).trans
      (show ratioEven eP ^ (eP+2) ≤ ratioEven eP by rw [pow_succ];exact mul_le_of_le_one_left (ratioEven_pos eP).le (pow_le_one₀ (ratioEven_pos eP).le (ratioEven_lt eP).le)))
  rw [width16_ratio]
  exact mul_le_mul h (pow_le_pow_left₀ (by norm_num) hr _) (by positivity) ht

def rippleEven (o : Optic Z β) (C : ℝ) := 1 + 16 * (volumeFee o.ξ o.hi * C^(order eP))

theorem rippleEven_pos (o : Optic Z β) (C : ℝ) : 0 < rippleEven eP o C := by
  have := volumeFee_pos o.ξ o.hi
  have hC := (order_even eP).pow_nonneg C
  unfold rippleEven
  positivity

theorem rippleEven_bound (o : Optic Z β) (hl : Small (width t (i+l)))
    (hu : ‖u‖ ≤ C) {H : ℝ} (hY : 0 ≤ H) (hY' : Real.exp t ^4 ≤ H^(order eP)) :
    costEven eP (width t (i+l)) o.ξ u ≤ rippleEven eP o C * (fadeEven eP l * H) := by
  have h := fadeEven_nn eP l
  have := volumeFee_pos o.ξ o.hi
  have hC := (order_even eP).pow_nonneg C
  refine powerEven_linear eP (by positivity : 0 ≤ 16 * (volumeFee o.ξ o.hi * C^(order eP)))
    (mul_nonneg h hY) ((domain_feeEven eP hl o.hi le_rfl hu).trans ?_)
  refine (mul_le_mul_of_nonneg_left ((widthEven_short eP t i l).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hY' (by norm_num : (0:ℝ) ≤ 16)) (by positivity)))
      (by positivity : 0 ≤ volumeFee o.ξ o.hi * C^(order eP))).trans_eq (by rw [mul_pow (fadeEven eP l)]; ring)

def fluxEven (o : Optic Z β) (T C : ℝ) := rippleEven eP o C + 64*T*lightEven eP o

theorem fluxEven_nn (o : Optic Z β) (hT : 0 ≤ T) (C : ℝ) : 0 ≤ fluxEven eP o T C := by
  have hh := zero_lt_one.trans_le (lightEven_large eP o)
  have := rippleEven_pos eP o C
  unfold fluxEven
  positivity

theorem carriedEven_base {Y P D : ℝ} (o : Optic Z β)
    (hY : 0 ≤ Y) (hp : 0 ≤ P) (hd : 0 ≤ D) :
    Y ≤ carried16 o Y P D ∧ P ≤ carried16 o Y P D ∧
      lightEven eP o * P + D ≤ lightEven eP o * carried16 o Y P D := by
  have hc := mul_nonneg (by norm_num : (0:ℝ) ≤ 6) o.hc
  have he := mul_nonneg hc hd
  have hl := lightEven_large eP o
  unfold carried16
  refine ⟨by linarith, by linarith, ?_⟩
  have hf : 0 ≤ lightEven eP o := zero_le_one.trans hl
  linarith only [mul_le_mul_of_nonneg_right hl hd,mul_nonneg hf hY,mul_nonneg hf he]

theorem fluxEven_transfer {Y P D U J Q : ℝ} (o : Optic Z β)
    (hτ : 0 < τ) (hT : 0 ≤ T) (hY : 0 ≤ Y) (hp : 0 ≤ P) (hd : 0 ≤ D)
    (hq : Q ≤ J + T*U/τ) (hj : J ≤ rippleEven eP o C*(fadeEven eP l*Y))
    (hu : U ≤ s^2*(lightEven eP o*P+D)) (hw : s^2 ≤ 64*τ*fadeEven eP l) :
    Q ≤ fluxEven eP o T C * fadeEven eP l * carried16 o Y P D := by
  obtain ⟨h₁,_,h₂⟩ := carriedEven_base eP o hY hp hd
  have h₃ := rippleEven_pos eP o C
  have h₄ := fadeEven_nn eP l
  have h₅ := hY.trans h₁
  have h₆ := zero_lt_one.trans_le (lightEven_large eP o)
  refine hq.trans ((add_le_add (hj.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ h₄) h₃.le))
    (show T*U/τ ≤ T*(64*τ*fadeEven eP l*(lightEven eP o * carried16 o Y P D))/τ from ?_)).trans_eq ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hu.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hw (by positivity)))) hT) hτ.le
  · unfold fluxEven
    field_simp
    ring


variable {Y : ℝ}

def amplitudeEven (o : Optic Z β) (hG : matrixCube G (1/8)) (v : UnitTorusDomain)
    (t Y : ℝ) (i : ℕ) :=
  carried16 o Y (fieldEven eP (reads hG v t i))
    (costEven eP (width t i) o.ξ ((matrixHeat G hG).D v))

theorem amplitudeEven_nn (o : Optic Z β) (hG : matrixCube G (1/8)) (v : UnitTorusDomain)
    (i : ℕ) (hY : 0 ≤ Y) : 0 ≤ amplitudeEven eP o hG v t Y i :=
  hY.trans (carriedEven_base eP o hY (fieldEven_nn eP _) (costEven_nn eP _ _ _)).1

def turnoverEven (o : Optic Z β) (T C : ℝ) := (1+6*o.C) * fluxEven eP o T C

theorem turnoverEven_nn (o : Optic Z β) (hT : 0 ≤ T) (C : ℝ) :
    0 ≤ turnoverEven eP o T C := by
  have hc := o.hc
  exact mul_nonneg (by positivity) (fluxEven_nn eP o hT C)

theorem cycleEven_bound (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain) (b : Bare a z K)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hY : 0 ≤ Y) (hY' : Real.exp t^4 ≤ Y^(order eP))
    (hs : width t i^2 ≤ 64*a.τ) (l : ℕ) :
    costEven eP (width t (i+l+1)) o.ξ ((matrixHeat G hG).D v) ≤
      fluxEven eP o (feeFactor q*q.setup.M+K) C * fadeEven eP l *
        amplitudeEven eP o hG v t Y (i+l) := by
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hk := b.nonneg ht
  have hK := feeFactor_pos q
  have hM := q.setup.nonneg
  have hw := h.small.shrink (width_pos t (i+l)) (width_le t (i+l))
  refine fluxEven_transfer eP o ht (by positivity) hY (fieldEven_nn eP _) (costEven_nn eP _ _ _)
    ((costEven_increasing eP (width_pos t (i+l+1)) (width16_decrease (Nat.le_succ _))
      o.hi.le _).trans (full_costEven eP h b v (width t (i+l)) o.ξ))
    (rippleEven_bound eP o hw hv hY hY') (localEven eP o hG v hw) (widthEven_local eP t i l hs)

theorem cycleEven (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain) (b : Bare a z K)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hY : 0 ≤ Y) (hY' : Real.exp t^4 ≤ Y^(order eP))
    (hs : width t i^2 ≤ 64*a.τ) (l : ℕ) :
    amplitudeEven eP o hG v t Y (i+l+1) ≤
      (1+turnoverEven eP o (feeFactor q*q.setup.M+K) C * fadeEven eP l) *
        amplitudeEven eP o hG v t Y (i+l) := by
  have hw := h.small.shrink (width_pos t (i+l)) (width_le t (i+l))
  have hc := o.hc
  have h₁ := fieldEven_next eP o v hG hw
  have h₂ := mul_le_mul_of_nonneg_left (cycleEven_bound eP o h v b hv hY hY' hs l)
    (show 0 ≤ 1+6*o.C by positivity)
  have h₃ := costEven_nn eP (width t (i+l)) o.ξ ((matrixHeat G hG).D v)
  unfold turnoverEven
  unfold amplitudeEven carried16 at h₂ ⊢
  linarith only [h₁,h₂,h₃]

end Critical.Shield.Spatial.Quartic


