import Critical.ResidualStable

/-! Uniform comparison with a compact proxy for the full inverse.
Only a bound on the actual change of the potential is needed. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsExactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsExactTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


def fullPrice (A B C δ : ℝ) := 256*B^2*C+nearPrice A B C δ

theorem full_nn (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 < δ) :
    0 ≤ fullPrice A B C δ := by unfold fullPrice nearPrice statePrice; positivity

theorem exact_meas (f g : H) : Measurable (exactPair y f g) :=
  (innerSL ℂ f).measurable.comp (y.field_meas g)

variable {Y₀ : H → H → Ω → ℂ} {b₀ : Contact (Tape j) δ}

def Responsive (y : Contact (Tape j) δ) (w A D κ : ℝ) : Prop :=
  ∀ {R : ℝ}, D*w ≤ R → ∀ {u v : Tape j} {x : UnitTorus}, matchOn j u v x R →
    ∀ f, Inside f x (R/4) →
    y.S*‖y.b.V u f-y.b.V v f‖ ≤ A*Real.exp (-(κ*(R/w)))*‖f‖

theorem Frame.localized (h : Frame b₀ w B C κ) (ha : 0 ≤ A) (hd : 8 ≤ D)
    (hk : 0 ≤ κ) (hs : Responsive b₀ w A D κ)
    (hm : Measurable T₀) (he : ∀ f g z, Y₀ f g z = exactPair b₀ f g (T₀ z)) :
    Local P T₀ Y₀ w (fullPrice A B C δ) D κ := by
  have hw := h.lower
  have hb := h.cost
  have hc := h.price
  have hδ := b₀.pos
  have hE := full_nn ha hb hc hδ
  have hh (f g) : Measurable (Y₀ f g) := by
    rw [funext (he f g)]
    exact (exact_meas b₀ f g).comp hm
  constructor
  · intro x x' f g R hf hg hr hx
    refine RMS.of_bound (hh f g) (by unfold toll; positivity) fun z => ?_
    rw [he]
    refine (h.far (T₀ z) hf hg ((mul_le_mul_of_nonneg_right hd hw.le).trans hr) hx).trans ?_
    have hp : 0 ≤ nearPrice A B C δ := by unfold nearPrice statePrice; positivity
    unfold toll fullPrice
    gcongr
    exact le_add_of_nonneg_right hp
  intro x x' f g R hf hg hr _
  let F := exactPair b₀ f g
  have hF : Measurable F := exact_meas b₀ _ _
  have hn : Measurable (patched T₀ x R F) := hF.comp ((measurable_splice _ _ _).comp hm)
  refine ⟨F,hF,RMS.of_bound ((hh f g).sub hn) (by unfold toll;positivity) ?_⟩
  intro z
  have hr' := (mul_le_mul_of_nonneg_right hd hw.le).trans hr
  have hr₀ : 0 < R := by linarith only [hr',hw]
  rw [he]
  refine (h.near (T₀ z) (splice x (12*R) R (T₀ z)) hf hg hr' ha ?_).trans ?_
  · intro u hu
    have hs' := hs (by linarith only [hr,hr₀] : D*w ≤ 12*R)
      (x := x) (splice_inner hr₀ (T₀ z)) u (hu.mono (by linarith only))
    refine hs'.trans ?_
    gcongr
    linarith only [hr₀]
  · unfold toll fullPrice
    gcongr
    exact le_add_of_nonneg_left (by positivity)


end Residual

end Critical.Trajectory.FirstContact.Outer
