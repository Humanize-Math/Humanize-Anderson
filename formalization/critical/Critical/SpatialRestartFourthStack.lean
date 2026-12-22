import Critical.SpatialRestartFourthDamp
import Critical.SpatialRestartFourthMix
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticStackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

theorem Heat.push_sub (h : Heat) (f g : Field) : h.push (f-g) = h.push f - h.push g := by
  rw [push,push,push,avg_sub,smul_sub]

theorem Heat.repeated (h : Heat) (f : Field) (n : ℕ) :
    mass (f - h.push^[n] f) ≤ (2^n-1)*128*mass (f-h.push f) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    have hi := mass_mix (h.push (f-h.push^[n] f)) (f-h.push f)
    have he : h.push (f-h.push^[n] f) + (f-h.push f) = f - h.push (h.push^[n] f) := by
      rw [h.push_sub]; abel
    rw [he] at hi
    linarith only [hi,h.contract (f-h.push^[n] f),ih]

structure Stack (P : ℕ → Heat) (F : ℕ → Field) : Prop where
  read : ∀ i, (P i).push (F (i+1)) = F i
  power : ∀ i n, i ≤ n → (P i).push = ((P n).push)^[4^(n-i)]

def diff (F : ℕ → Field) (i : ℕ) := F (i+1)-F i

namespace Stack
variable {P : ℕ → Heat} {F : ℕ → Field} (h : Stack P F)
include h

theorem delayed (i : ℕ) :
    ∃ G : Field, diff F i = (P (i+1)).push G ∧ mass G ≤ 1920*mass (diff F (i+1)) := by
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
  · have hh := p.repeated f 4
    have he : f-p.push f = diff F (i+1) := by
      unfold f p diff
      rw [h.read (i+1)]
    rw [he] at hh
    norm_num at hh
    exact hh

theorem osc_scaled (hin : i ≤ n) (f : Field) :
    4^(n-i)*osc (P n).law ((P i).push f) ≤ 4*mass f := by
  have he := (P n).iterates f (4^(n-i))
  rw [← h.power i n hin,Nat.cast_pow,Nat.cast_ofNat] at he
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (osc_nn _ _)) he

theorem osc_diff (hin : i < n) :
    4^(n-(i+1))*osc (P n).law (diff F i) ≤ 7680*mass (diff F (i+1)) := by
  obtain ⟨G,he,hG⟩ := h.delayed i
  rw [he]
  refine (h.osc_scaled (show i+1 ≤ n from hin) G).trans ?_
  linarith only [hG]

end Stack

end Critical.Shield.Spatial.Quartic
