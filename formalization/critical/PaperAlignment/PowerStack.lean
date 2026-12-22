import PaperAlignment.PowerDamp
import PaperAlignment.PowerMix

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenStackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Powers Moment
variable (d : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

theorem Heat.repeatedEven (h : Heat) (f : Field) (n : ℕ) :
    massP (order d) (f - h.push^[n] f) ≤ (2^n-1)*Moment.mix d*massP (order d) (f-h.push f) := by
  induction n with
  | zero => simp [massP]
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    have hi := massEven_mix d (h.push (f-h.push^[n] f)) (f-h.push f)
    have he : h.push (f-h.push^[n] f) + (f-h.push f) = f - h.push (h.push^[n] f) := by
      rw [h.push_sub]; abel
    rw [he] at hi
    linarith only [hi,h.contractEven d (f-h.push^[n] f),ih]

namespace Stack
variable {P : ℕ → Heat} {F : ℕ → Field} (h : Stack P F)
include h

theorem delayedEven (i : ℕ) :
    ∃ G : Field, diff F i = (P (i+1)).push G ∧ massP (order d) G ≤ 15*Moment.mix d*massP (order d) (diff F (i+1)) := by
  let p := P (i+1)
  let f := F (i+2)
  refine ⟨f - p.push^[4] f,?_,?_⟩
  · have hh : F i = p.push^[4] (p.push f) := by
      have he := h.read i
      rw [h.power i (i+1) (Nat.le_succ i),Nat.add_sub_cancel_left,pow_one] at he
      unfold p f
      rw [h.read (i+1)]
      exact he.symm
    rw [p.push_sub,←Function.iterate_succ_apply' p.push 4 f,Function.iterate_succ_apply,
      diff,hh]
    exact congrArg (fun z => z - p.push^[4] (p.push f)) (h.read (i+1)).symm
  · have hh := p.repeatedEven d f 4
    have he : f-p.push f = diff F (i+1) := by
      unfold f p diff
      rw [h.read (i+1)]
    rw [he] at hh
    simpa only [show (2:ℝ)^4-1 = 15 by norm_num] using hh

theorem oscEven_scaled (hin : i ≤ n) (f : Field) :
    4^(n-i)*oscEven d (P n).law ((P i).push f) ≤ Moment.lower d*massP (order d) f := by
  have he := (P n).iteratesEven d f (4^(n-i))
  rw [← h.power i n hin,Nat.cast_pow,Nat.cast_ofNat] at he
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (oscEven_nn d _ _)) he

theorem oscEven_diff (hin : i < n) :
    4^(n-(i+1))*oscEven d (P n).law (diff F i) ≤ (Moment.lower d*15*Moment.mix d)*massP (order d) (diff F (i+1)) := by
  obtain ⟨G,he,hG⟩ := h.delayedEven d i
  rw [he]
  refine (h.oscEven_scaled d (show i+1 ≤ n from hin) G).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hG (Moment.lower_pos d).le]

end Stack

def geometricEven (F : ℕ → Field) : ℕ → ℝ
  | 0 => Moment.lower d*massP (order d) (F 1)
  | j+1 => geometricEven F j/2 + (Moment.lower d*15*(Moment.mix d)^2)*massP (order d) (diff F (j+1))

theorem geometricEven_nn (F : ℕ → Field) (n : ℕ) : 0 ≤ geometricEven d F n := by
  have hl := Moment.lower_pos d
  have hm := Moment.mix_pos d
  induction n with
  | zero => rw [geometricEven]; exact mul_nonneg (by positivity) (massEven_nn d _)
  | succ n ih =>
    rw [geometricEven]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (massEven_nn d _))

namespace Stack
variable {P : ℕ → Heat} {F : ℕ → Field} (h : Stack P F)
include h

theorem oscEven_bank (hi : i ≤ n) :
    4^(n-i)*oscEven d (P n).law (F i) ≤ geometricEven d F i := by
  induction i with
  | zero =>
    have he := h.oscEven_scaled d (Nat.zero_le n) (F 1)
    rw [h.read 0] at he
    exact he
  | succ i ih =>
    have hh := oscEven_mix d (P n).law (F i) (diff F i)
    rw [show F i + diff F i = F (i+1) by unfold diff;abel] at hh
    have hc := mul_le_mul_of_nonneg_left hh (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) (n-(i+1)))
    have he := ih (by omega)
    rw [show n-i=n-(i+1)+1 by omega,pow_succ] at he
    simp only [geometricEven]
    linarith only [hc,he,mul_le_mul_of_nonneg_left (h.oscEven_diff d hi) (Moment.mix_pos d).le]

theorem oscEven_terminal (n : ℕ) :
    oscEven d (P n).law (F (n+1)) ≤ 2*geometricEven d F n + (Moment.lower d*Moment.mix d)*massP (order d) (diff F n) := by
  have hh := oscEven_mix d (P n).law (F n) (diff F n)
  rw [show F n + diff F n = F (n+1) by unfold diff; abel] at hh
  have he := h.oscEven_bank d (le_refl n)
  rw [Nat.sub_self,pow_zero,one_mul] at he
  linarith only [hh,he,mul_le_mul_of_nonneg_left ((P n).dissipateEven d (diff F n)) (Moment.mix_pos d).le,
    mul_nonneg (mul_nonneg (Moment.lower_pos d).le (Moment.mix_pos d).le)
      (massEven_nn d ((P n).push (diff F n)))]

end Stack

end Critical.Shield.Spatial.Quartic


