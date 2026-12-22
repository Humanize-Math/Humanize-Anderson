import PaperAlignment.PowerStack

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Powers Moment
variable {d : ℕ} {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

def bankCost (d : ℕ) := Moment.lower d + 4*(Moment.lower d*15*(Moment.mix d)^2)
def gainCost (d : ℕ) :=
  2*Moment.upper d + 1 + Moment.upper d*(2*bankCost d + Moment.lower d*Moment.mix d)
theorem bankCost_pos (d : ℕ) : 0 < bankCost d := by
  have hl := Moment.lower_pos d
  unfold bankCost
  positivity
theorem gainCost_pos (d : ℕ) : 0 < gainCost d := by
  have hl := Moment.lower_pos d
  have hu := Moment.upper_pos d
  have hm := Moment.mix_pos d
  have := bankCost_pos d
  unfold gainCost
  positivity
variable {P : ℕ → Heat} {F : ℕ → Field} {B : ℝ} {a : ℕ → ℝ}

/-- The error allowance may decay geometrically before reaching its uniform value. -/
structure ScheduleEven (d : ℕ) (P : ℕ → Heat) (F : ℕ → Field) (n : ℕ) (B : ℝ) (a : ℕ → ℝ) : Prop where
  stack : Stack P F
  nn : 0 ≤ B
  start : massP (order d) (F 1) ≤ a 0 ^(d+2) * B
  pos : ∀ i < n, 0 < a i
  small : ∀ i < n, gainCost d * a i ≤ 1/2
  slow : ∀ i, i+1 < n → (a i)^(d+2) ≤ 3/2*(a (i+1))^(d+2)
  kill : ∀ i < n, 1-(P i).rate^(order d) ≤ a i
  increment : ∀ i < n, massP (order d) (diff F i) ≤ a i ^(d+2) * (B+massP (order d) (F (i+1)))

namespace ScheduleEven
variable (h : ScheduleEven d P F n B a)
include h

theorem mono (i : ℕ) : B+massP (order d) (F i) ≤ B+massP (order d) (F (i+1)) := by
  have he := (P i).contractEven d (F (i+1))
  rw [h.stack.read i] at he
  exact add_le_add le_rfl he

theorem envelope (hi : i < n) :
    geometricEven d F i ≤ bankCost d*(a i ^(d+2) * (B+massP (order d) (F (i+1)))) := by
  induction i with
  | zero =>
    rw [geometricEven]
    have hp := h.pos 0 hi
    have h₁ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (massEven_nn d (F 1)) : B ≤ _) (show 0 ≤ a 0 ^(d+2) by positivity)
    exact (mul_le_mul_of_nonneg_left (h.start.trans h₁) (Moment.lower_pos d).le).trans
      (mul_le_mul_of_nonneg_right (show Moment.lower d ≤ bankCost d by
        have hL := Moment.lower_pos d
        exact le_add_of_nonneg_right (by positivity))
        (mul_nonneg (by positivity) (add_nonneg h.nn (massEven_nn d _))))
  | succ i ih =>
    rw [geometricEven]
    have hp := h.pos (i+1) hi
    have hm := Moment.mix_pos d
    have hl := Moment.lower_pos d
    have h₁ : 0 ≤ B+massP (order d) (F (i+1)) := add_nonneg h.nn (massEven_nn d _)
    have h₂ := mul_le_mul (h.slow i hi) (h.mono (i+1)) h₁ (by positivity)
    have h₃ : 0 ≤ a (i+1)^(d+2)*(B+massP (order d) (F (i+2))) :=
      mul_nonneg (by positivity) (add_nonneg h.nn (massEven_nn d _))
    have hv := mul_le_mul_of_nonneg_left h₂ (bankCost_pos d).le
    have hw := mul_le_mul_of_nonneg_left (h.increment (i+1) hi)
      (by positivity : 0 ≤ Moment.lower d*15*(Moment.mix d)^2)
    have ht := mul_nonneg hl.le h₃
    specialize ih (by omega)
    unfold bankCost at *
    linarith only [ih,hv,hw,ht]

theorem gain (hi : i < n) :
    massP (order d) (F (i+1)) - massP (order d) (F i) ≤ gainCost d * a i * (B + massP (order d) (F (i+1))) := by
  have hp := h.pos i hi
  have he := (P i).upperEven d (F (i+1)) hp.le
  rw [h.stack.read i] at he
  have hr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.kill i hi) (by positivity : 0 ≤ a i ^(d+1)))
    (massEven_nn d (F (i+1)))
  apply le_of_mul_le_mul_left _ (show 0 < a i^(d+1) by positivity)
  have hc : 0 ≤ a i^(d+2) * massP (order d) (F (i+1)) :=
    mul_nonneg (by positivity) (massEven_nn d _)
  have hb : 0 ≤ a i^(d+2) * B := mul_nonneg (by positivity) h.nn
  have hu := Moment.upper_pos d
  have hl := Moment.lower_pos d
  have hm := Moment.mix_pos d
  have h₁ := mul_le_mul_of_nonneg_left (h.stack.oscEven_terminal d i) hu.le
  have h₂ := mul_le_mul_of_nonneg_left (h.envelope hi) hu.le
  have h₃ := mul_le_mul_of_nonneg_left (h.increment i hi)
    (by positivity : 0 ≤ Moment.upper d * (Moment.lower d*Moment.mix d))
  unfold gainCost
  rw [pow_succ (a i) (d+1)] at he h₂ h₃ hb
  linarith only [he,hr,h₁,h₂,h₃,hb,mul_nonneg hu.le hb]

theorem step (hi : i < n) :
    B+massP (order d) (F (i+1)) ≤ (B+massP (order d) (F i))*Real.exp ((2*gainCost d)*a i) := by
  have hy : 0 ≤ B+massP (order d) (F (i+1)) := add_nonneg h.nn (massEven_nn d _)
  have h₁ : B+massP (order d) (F (i+1)) ≤ 2*(B+massP (order d) (F i)) := by
    linarith only [h.gain hi,mul_le_mul_of_nonneg_right (h.small i hi) hy]
  have hp := h.pos i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (add_nonneg h.nn (massEven_nn d _)))
  linarith only [h.gain hi,mul_le_mul_of_nonneg_left h₁ (mul_nonneg (gainCost_pos d).le hp.le)]

theorem bound :
    massP (order d) (F n) ≤ (1+a 0^(d+2))*B * Real.exp ((2*gainCost d)*∑ i ∈ Finset.range n, a i) := by
  have hh (j : ℕ) (hj : j ≤ n) :
      B+massP (order d) (F j) ≤ (1+a 0^(d+2))*B * Real.exp ((2*gainCost d)*∑ i ∈ Finset.range j, a i) := by
    induction j with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,mul_zero,Real.exp_zero,mul_one]
      linarith only [h.mono 0,h.start]
    | succ j ih =>
      rw [Finset.sum_range_succ,mul_add,Real.exp_add,←mul_assoc]
      exact (h.step hj).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_pos _).le)
  exact (le_add_of_nonneg_left h.nn).trans (hh n le_rfl)

end ScheduleEven

end Critical.Shield.Spatial.Quartic


