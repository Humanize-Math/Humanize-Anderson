import Critical.ResidualTruncate
import Critical.ResidualSupport
import Critical.ResidualBudget

/-! No operator-norm bound on the Gaussian field is needed for
the distant cubic. Both outer waves are localized before pairing. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsFarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsFarTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


theorem budget_terms (γ c : ℝ) (f : H) (z : Ω) :
    let T := source φ W i y.S γ z
    let A := budget φ W i y γ c f z
    ‖T f‖^2 ≤ A ∧ ‖drift y c f‖^2 ≤ A ∧ ‖T (wave φ W i y γ f z)‖^2 ≤ A := by
  intro T A
  have hh {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) :
      b ≤ a+b+d+e ∧ d ≤ a+b+d+e ∧ e ≤ a+b+d+e := by constructor; linarith; constructor <;> linarith
  exact hh (sq_nonneg ‖f‖) (sq_nonneg ‖T f‖) (sq_nonneg ‖drift y c f‖)
    (sq_nonneg ‖T (wave φ W i y γ f z)‖)

private theorem add_five {a b c d : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B)
    (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) (hd : ‖d‖ ≤ B+B) :
    ‖a-(b+c)+d‖ ≤ 5*B :=
  (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ha ((norm_add_le _ _).trans (add_le_add hb hc)))) hd).trans_eq (by ring))

theorem born_far_point (h : Rapid (y.a.shortGreen y.s) w C κ) (hw : 0 < w)
    (ht : y.S=w^2) (hc : 0 ≤ C) (hf : Probe w x f) (hg : Probe w x' g)
    (hr : 4*w ≤ R) (hx : R ≤ dist x x') (γ c : ℝ) (z : Ω) :
    y.S*‖bornPair φ W i y γ c f g z‖ ≤ 5*(C*Real.exp (-(κ*(R/w))))*
      (budget φ W i y γ c f z+budget φ W i y γ c g z) := by
  let T := source φ W i y.S γ z
  let u := wave φ W i y γ f z
  let v := wave φ W i y γ g z
  let Z := drift y c
  have hu := wave_cut φ W i y h hw ht hf.inside γ z R
  have hv := wave_cut φ W i y h hw ht hg.inside γ z R
  have hi := cut_inside x R u
  have hj := cut_inside x' R v
  have hs : Inside (T f) x w := source_inside φ W i γ _ z hf.inside
  have hs' : Inside (T g) x' w := source_inside φ W i γ _ z hg.inside
  have hz : Inside (Z f) x w := drift_inside y c hf.inside
  have hz' : Inside (Z g) x' w := drift_inside y c hg.inside
  obtain ⟨ha,hb,hd⟩ := budget_terms φ W i y γ c f z
  obtain ⟨ha',hb',hd'⟩ := budget_terms φ W i y γ c g z
  have ht' : 0 ≤ C*Real.exp (-(κ*(R/w))) := by positivity
  have hh : w+w < dist x x' := by linarith only [hr,hx,hw]
  rw [← Real.norm_of_nonneg y.positive.le,← Complex.norm_real,← norm_mul,
    bilinear_eq,form_scaled]
  change ‖⟪f,T g⟫_ℂ - ⟪f,Z g⟫_ℂ + ⟪T f,v⟫_ℂ -
    (⟪u,Z g⟫_ℂ + ⟪Z f,v⟫_ℂ) + ⟪u,T v⟫_ℂ‖ ≤ _
  rw [hf.inside.disjoint hs' hh,hf.inside.disjoint hz' hh,sub_zero,zero_add,mul_assoc (5:ℝ)]
  apply add_five
  · exact right_small (hs.disjoint hj (by linarith only [hr,hx,hw])) ht' hv le_rfl
      (by rw [add_comm];exact add_le_add ha ha')
  · exact left_small (hi.disjoint hz' (by linarith only [hr,hx,hw])) ht' hu le_rfl
      (add_le_add ha hb')
  · exact right_small (hz.disjoint hj (by linarith only [hr,hx,hw])) ht' hv le_rfl
      (by rw [add_comm];exact add_le_add hb ha')
  · exact cubic_small (scaled_symm φ W i y.S γ z)
      (hi.disjoint (source_inside φ W i γ _ z hj) (by linarith only [hr,hx,hw]))
      ht' hu hv (source_cut φ W i y.S γ z x R u) (add_le_add ha hd')
      (by rw [add_comm]; exact add_le_add hd ha')

end Residual

end Critical.Trajectory.FirstContact.Outer
