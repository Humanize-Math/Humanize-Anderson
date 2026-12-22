import Critical.OriginJetPair

/-! Integrable envelopes for the differentiated local readings. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "μ" => (P : Measure Z)

def Paid (P : ProbabilityMeasure Z) (X : Z → ℝ) (C : ℝ) :=
  ∃ E : Z → ℝ, Integrable E (P : Measure Z) ∧ (∫ z, E z ∂(P : Measure Z)) ≤ C ∧
    ∀ᵐ z ∂(P : Measure Z), |X z| ≤ E z

namespace Paid
variable {F G X : Z → ℝ} {U V : Z → Op}

theorem re {T : Z → ℂ} (ht : Majorized P T C) :
    Paid P (fun z => (T z).re) C := by
  obtain ⟨f,hi,hb,hh⟩ := ht
  exact ⟨f,hi,hb,.of_forall fun z => (Complex.abs_re_le_norm _).trans (hh z)⟩

theorem mono (hf : Paid P F C) (h : ∀ᵐ z ∂μ, |X z| ≤ |F z|) :
    Paid P X C := by
  obtain ⟨f,hi,hb,hh⟩ := hf
  exact ⟨f,hi,hb,h.mp (hh.mono fun _ hx hy => hy.trans hx)⟩

theorem combine (hf : Paid P F C) (hg : Paid P G D) (h : ∀ᵐ z ∂μ, |X z| ≤ |F z|+|G z|) :
    Paid P X (C+D) := by
  obtain ⟨f,hi,hb,hh⟩ := hf
  obtain ⟨g,hi',hb',hh'⟩ := hg
  refine ⟨fun z => f z+g z,hi.add hi',?_,?_⟩
  · rw [integral_add hi hi']
    exact add_le_add hb hb'
  · filter_upwards [h,hh,hh'] with z hz h₁ h₂
    exact hz.trans (add_le_add h₁ h₂)

theorem add (hf : Paid P F C) (hg : Paid P G D) :
    Paid P (fun z => F z+G z) (C+D) :=
  hf.combine hg (.of_forall fun _ => abs_add_le _ _)

theorem sub (hf : Paid P F C) (hg : Paid P G D) :
    Paid P (fun z => F z-G z) (C+D) :=
  hf.combine hg (.of_forall fun _ => abs_sub _ _)

theorem mul (hf : Paid P F C) (ht : 0 ≤ t) :
    Paid P (fun z => t*F z) (t*C) := by
  obtain ⟨f,hi,hb,hh⟩ := hf
  refine ⟨fun z => t*f z,hi.const_mul _,?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb ht
  · filter_upwards [hh] with z hz
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hz ht

theorem restrict (hf : Paid P F C) (S : Set Z) :
    Paid P (S.indicator F) C :=
  hf.mono (.of_forall fun z => by
    by_cases hz : z ∈ S <;> simp [hz])

theorem integral (hf : Paid P F C) : |∫ z, F z ∂μ| ≤ C := by
  obtain ⟨f,hi,hb,hh⟩ := hf
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hi (by simpa only [Real.norm_eq_abs] using hh)).trans hb

theorem pair (hX : ShiftTests P U k r C) (hY : ShiftTests P V (-k) r D) :
    Paid P (fun z => (pairDelta k (U z) (V z)).re) (4*r^2*C*D) :=
  re (pair_price hX hY)

theorem hot (hX : ShiftTests P U k r C) {S : Set Z} (hs : MeasurableSet S) (hr : 0 ≤ r) :
    Paid P (S.indicator fun z => (pairDelta k (U z) 1).re)
      (4*r^2*C*Real.sqrt ((μ).real S)) := by
  classical
  let V := fun z => if z ∈ S then (1:Op) else 0
  have hh : ShiftTests P V (-k) r (Real.sqrt ((μ).real S)) := by
    have hz (c : ℝ) (hc : 0 ≤ c) : Tested P (fun _ => 0) c :=
      ⟨fun _ => 0,⟨hc,fun _ => le_rfl,measurable_const,integrable_const _,by simp [sq_nonneg]⟩,
      fun _ => (norm_zero).le⟩
    have he (z) : Outer.Modulation.bracket (Outer.Modulation.shift (- -k)) (V z) = 0 := by
      unfold V
      split <;> simp [Outer.Modulation.bracket]
    constructor
    · let f := S.indicator (fun _ => (1:ℝ))
      have he' : (fun z => f z ^ 2) = f := by
        ext z
        by_cases hz : z ∈ S <;> simp [f,hz]
      refine ⟨f,⟨Real.sqrt_nonneg _,?_,measurable_const.indicator hs,?_,?_⟩,?_⟩
      · intro z
        by_cases hz : z ∈ S <;> simp [f,hz]
      · rw [he']
        exact (integrable_const (1:ℝ)).indicator hs
      · rw [he',Real.sq_sqrt measureReal_nonneg]
        unfold f
        rw [integral_indicator hs,
          setIntegral_const,smul_eq_mul,mul_one]
      · intro z
        by_cases hz : z ∈ S <;> simp [V,f,hz,(torusOperatorMode_orthonormal 1).norm_eq_one]
    · simp only [he,ContinuousLinearMap.zero_apply]
      exact hz _ (by positivity)
    · simp only [double,he,show Outer.Modulation.bracket (Outer.Modulation.shift (- -k))
        0 = 0 by simp [Outer.Modulation.bracket],ContinuousLinearMap.zero_apply]
      exact hz _ (by positivity)
  refine (pair hX hh).mono (.of_forall fun z => ?_)
  by_cases hz : z ∈ S <;> simp [hz,V]

end Paid
end Critical.Shield.Method.Vary.Gauge.Shot
