import PaperAlignment.CommonAcrossSigned

/-! Two independent plans and screening methods at common input noise and parameters. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAcrossMassUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

theorem ordered_across (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup) {U V J' J'' : ℝ}
    (hA : 0 < A) (ha : A ≤ U) (hj : J ≤ J')
    (hv : ∀ᶠ M in atTop, Available W φ m B J' U M)
    (ha' : A ≤ V) (hJ : J ≤ J'') (hv' : ∀ᶠ M in atTop, Available W φ m' B J'' V M) :
    ∀ᶠ M in atTop, ∀ {x x' : Trajectory.Body} {a : Course (Space Ω) m} {b : Course (Space Ω) m'} {t : ℝ} {i j : ℕ},
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      x'.1 ≤ x.1 → StripChoice W φ m B M x a → StripChoice W φ m' B M x' b →
      Face a t i → Face b t j → t ≤ -β*M →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      x.1 - x'.1 ≤ (4*A+120/β)*x.2.1^2*((Real.exp t)^2)⁻¹ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  obtain ⟨L,hL⟩ := eventually_atTop.mp hv'
  filter_upwards [signed_across P q q',eventually_ge_atTop (N+1),eventually_ge_atTop (L+1),
    eventually_ge_atTop (256*A)] with M h hm hl hn
  have hv (l : ℝ) (hl : M-1 ≤ l) := hN l (by linarith only [hm,hl])
  have hv' (l : ℝ) (hl' : M-1 ≤ l) := hL l (by linarith only [hl,hl'])
  obtain ⟨v⟩ := (hv' M (by linarith only)).actual
  obtain ⟨g⟩ := (hv M (by linarith only)).actual
  intro x x' a b t i j hx hx' he ho h₁ h₂ hi hj' ht hc hc'
  obtain ⟨n,y,sa,_,hy,_,hu,_⟩ :=
    h₁.control hv (safe_extend hx hj) hi ht (strict_extend hc ha)
  obtain ⟨n',z,sb,pb,hz,_,_,_⟩ :=
    h₂.control hv' (safe_extend hx' hJ) hj' ht (strict_extend hc' ha')
  have hD := (h₁.across h₂ g v hx hx' he).2
  rw [← neg_sub x.1 x'.1] at hD
  have hq : M⁻¹ ≤ x.2.1^2 :=
    (variance_lower g x).trans_eq (congrArg (·^2) (values g.pos x hx.toInside).2.1)
  have hb := hc i le_rfl t hi.inside le_rfl
  have hb' := hc' j le_rfl t hj'.inside le_rfl
  rw [h₁.variance hx g] at hb
  rw [h₂.variance hx' v,← he] at hb'
  exact displacement_across q hy hz (sub_nonneg.mpr ho) g.pos hq
    (shift_small hA hn g.pos hx) hb.le hb'.le (h sa sb hD (sub_nonneg.mpr ho) hj' pb hy hz hu)

def AcrossMass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup) (B A J M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧ Nonempty (Gauge W φ m' B M) ∧
    ∀ (x x' : Trajectory.Body) (a : Course (Space Ω) m) (b : Course (Space Ω) m')
      (t : ℝ) (i j : ℕ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      StripChoice W φ m B M x a → StripChoice W φ m' B M x' b →
      Face a t i → Face b t j → t ≤ -β*M →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      |x.1-x'.1| ≤ (4*A+120/β)*x.2.1^2*((Real.exp t)^2)⁻¹

theorem paper_mass_across
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β → ∀ A J : ℝ, 0 < A →
        ∀ᶠ M in atTop, AcrossMass W φ m m' B A J M := by
  filter_upwards [common_available W φ hu] with B he
  intro q q' m m' d hh hd hδ d' hh' hd' hδ' A J hA
  obtain ⟨U,J',ha,hj,hv⟩ := he q m d hh hd hδ A J
  obtain ⟨V,J'',ha',hJ,hv'⟩ := he q' m' d' hh' hd' hδ' A J
  filter_upwards [ordered_across W φ m m' hA ha hj hv ha' hJ hv',
    ordered_across W φ m' m hA ha' hJ hv' ha hj hv,hv,hv'] with M h h' hm hm'
  refine ⟨hm.actual,hm'.actual,?_⟩
  intro x x' a b t i j hx hx' he h₁ h₂ hi hj' ht hc hc'
  rcases le_total x'.1 x.1 with hle|hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h hx hx' he hle h₁ h₂ hi hj' ht hc hc'
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle),he]
    exact h' hx' hx he.symm hle h₂ h₁ hj' hi ht hc' hc

#print axioms paper_mass_across
end Critical.Shield.Reset
