import PaperAlignment.CommonMass

/-! Displacement for the two schemes on a common capped prefix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


/-- The state components are the physical counterterm c, the coupling
g, and the kinetic matrix coordinate. Thus Q = g² and r = exp t.
For the terminal estimate take t = -βM. -/
def MassDisplacement (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B A J M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧
    ∀ (x x' : Trajectory.Body) (a b : Course (Space Ω) m) (t : ℝ) (i j : ℕ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      StripChoice W φ m B M x a → StripChoice W φ m B M x' b →
      Face a t i → Face b t j → t ≤ -β*M →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      |x.1-x'.1| ≤ (4*A+120/β)*x.2.1^2*((Real.exp t)^2)⁻¹

theorem paper_mass_two_schemes
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      β ≤ 10*q.δ → q.δ ≤ β → ∀ A J : ℝ, 0 < A →
        ∀ᶠ M in atTop, MassDisplacement W φ m B A J M := by
  filter_upwards [common_available W φ hu] with B he
  intro q m d hh hd hδ A J hA
  obtain ⟨U,J',ha,hj,hv⟩ := he q m d hh hd hδ A J
  filter_upwards [ordered_displacement W φ m hA ha hj hv,hv] with M h hm
  refine ⟨hm.actual,?_⟩
  intro x x' a b t i j hx hx' he h₁ h₂ hi hj' ht hc hc'
  rcases le_total x'.1 x.1 with hle|hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h hx hx' he hle h₁ h₂ hi hj' ht hc hc'
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle),he]
    exact h hx' hx he.symm hle h₂ h₁ hj' hi ht hc' hc

/-- Both estimates hold for the same selected physical scheme. -/
theorem constructed_common_mass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      β ≤ 10*q.δ ∧ q.δ ≤ β ∧ m.ReadyBasis φ (2+1) B ∧
      ∀ A J η : ℝ, 0 < A → β ≤ η → η ≤ 1 →
        ∀ᶠ M in atTop, CommonScalars W φ m B A J η M ∧ MassDisplacement W φ m B A J M := by
  filter_upwards [paper_common_scalar W φ hu,paper_mass_two_schemes W φ hu] with B h₁ h₂
  obtain ⟨q,m,hd,hδ,_,_,_,_,_,hh,_,hb,_,⟨d⟩,_⟩ :=
    Method.common_basis φ 2 B (fun _ : Fin 1 => pulse φ) (Density.normalize φ)
      (g := β) (M := 24) (K := 1) (C := 1) (H := 104)
      hβ hu hβ (by linarith) le_rfl zero_lt_one zero_lt_one (by norm_num)
  have hc : 103 < m.H := by linarith only [hh]
  exact ⟨q,m,hd,hδ,hb,fun A J η hA hη hη' =>
    (h₁ q m d hc hd hδ A J η hη hη').and (h₂ q m d hc hd hδ A J hA)⟩

#print axioms constructed_common_mass
end Critical.Shield.Reset
