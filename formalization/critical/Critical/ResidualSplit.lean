import Critical.ResidualApart

/-! Composition rules for short and long matrix entries. The
local functions are always evaluated on the same spliced sample. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsSubFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsSubTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}


variable {U₀ V₀ Z₀ : H → H → Ω → ℂ}

theorem Local.diff (h : Local P T₀ U₀ w A D κ) (k : Local P T₀ V₀ w B D κ)
    (he : ∀ f g z, Z₀ f g z = U₀ f g z - V₀ f g z) :
    Local P T₀ Z₀ w (A+B) D κ := by
  have ht (R) : toll w (A+B) κ R = toll w A κ R + toll w B κ R := by unfold toll;ring
  constructor
  · intro x x' f g R hf hg hr hx
    rw [funext (he f g),ht]
    exact (h.far hf hg hr hx).sub (k.far hf hg hr hx)
  intro x x' f g R hf hg hr hx
  obtain ⟨F,hF,hu⟩ := h.short hf hg hr hx
  obtain ⟨G,hG,hv⟩ := k.short hf hg hr hx
  refine ⟨fun z => F z-G z,hF.sub hG,?_⟩
  have hz (z) : Z₀ f g z-patched T₀ x R (fun z => F z-G z) z =
      U₀ f g z-patched T₀ x R F z-(V₀ f g z-patched T₀ x R G z) := by
    rw [he]; unfold patched; ring
  simp_rw [hz,ht]
  exact hu.sub hv

theorem Local.weaken {D' κ' : ℝ} (h : Local P T₀ U₀ w E D κ)
    (hw : 0 < w) (hd : 0 < D) (he : 0 ≤ E) (hd' : D ≤ D') (hk : κ' ≤ κ) :
    Local P T₀ U₀ w E D' κ' := by
  have ht {R : ℝ} (hr : D'*w ≤ R) : toll w E κ R ≤ toll w E κ' R := by
    have hh := (mul_pos (hd.trans_le hd') hw).trans_le hr
    unfold toll;gcongr
  constructor
  · intro x x' f g R hf hg hr hx
    exact (h.far hf hg ((mul_le_mul_of_nonneg_right hd' hw.le).trans hr) hx).weaken (ht hr)
  intro x x' f g R hf hg hr hx
  obtain ⟨F,hF,hg⟩ := h.short hf hg ((mul_le_mul_of_nonneg_right hd' hw.le).trans hr) hx
  exact ⟨F,hF,hg.weaken (ht hr)⟩

def exactPair (f g : H) (z : Ω) : ℂ := ⟪f,y.field z g⟫_ℂ

def bornPair (γ c : ℝ) (f g : H) (z : Ω) : ℂ :=
  ⟪f,polynomial (y.a.shortGreen y.s) (freeNoise φ W i γ z) (massDrift c) g⟫_ℂ

theorem split (γ c : ℝ) (f g : H) (z : Ω) :
    value φ W i y γ c f g z = exactPair y f g z - bornPair φ W i y γ c f g z := by
  rw [value,exactPair,bornPair,← inner_sub_right,← ContinuousLinearMap.sub_apply,y.return_error]
  rfl

end Residual

end Critical.Trajectory.FirstContact.Outer
