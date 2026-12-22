import Critical.AlarmColumnNear
import Critical.AlarmColumnChanges

/-! Estimate the change of a projected kernel using localization on
separated balls and the first absolute cost on each single ball.
A split at distance D in radius units gives the two displayed rates. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass ComplexConjugate
local instance colRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

def columnCost (K α D η E : ℝ) :=
  8*K^2 * (η*Real.exp (α*D/2) + E*Real.exp (-(α*D/2)))

theorem columnCost_nonneg {K α D η E : ℝ} (hη : 0 ≤ η) (hE : 0 ≤ E) :
    0 ≤ columnCost K α D η E := by unfold columnCost; positivity

variable {K α D η E w X : ℝ}

private theorem choose_cost (_hk : 1 ≤ K) (hα : 0 < α) (hη : 0 ≤ η) (hE : 0 ≤ E)
    {b u : ℝ} (hb : 0 < b)
    (hn : X ≤ 8*K^2*η/b)
    (hf : D ≤ u → X ≤ 8*K^2*E/b * Real.exp (-(α*u))) :
    X ≤ columnCost K α D η E/b * Real.exp (-(α*u/2)) := by
  unfold columnCost
  rw [mul_add,add_div,add_mul]
  rcases le_or_gt D u with h|h
  · refine (hf h).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [show 8*K^2*(E*Real.exp (-(α*D/2))) / b = 8*K^2*E/b * Real.exp (-(α*D/2)) by ring,
      mul_assoc _ (Real.exp _) _,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left h hα.le])) (by positivity)
  · refine hn.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [show 8*K^2*(η*Real.exp (α*D/2)) / b = 8*K^2*η/b * Real.exp (α*D/2) by ring,
      mul_assoc _ (Real.exp _) _,← Real.exp_add]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_left h.le hα.le]))

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {F G : Z → UnitTorus → ℂ}
    (h : ColumnMix μ F (K/w^2) (E/w^2) D α w)
    (g : ColumnMix μ G (K/w^2) (E/w^2) D α w)
    (hs : ∀ p, (∫ z, ‖F z p-G z p‖ ∂μ) ≤ η/w^2)
    (hw : 0 < w) (hk : 1 ≤ K) (hα : 0 < α) (hη : 0 ≤ η) (hE : 0 ≤ E)

include h g hs hw hk hα hη hE

theorem ColumnMix.pair_change (p q : UnitTorus) :
    ‖pairValue μ F p q - pairValue μ G p q‖ ≤
      (columnCost K α D η E / w^4) * radial (α/8) w (p-q) := by
  let R := dist p q/4
  have hR : R ≤ dist p q := by unfold R; linarith only [dist_nonneg (x := p) (y := q)]
  have he : radial (α/8) w (p-q) = Real.exp (-(α*(R/w)/2)) := by
    rw [radial,dist_zero_right,← dist_eq_norm]
    unfold R
    ring_nf
  rw [he]
  refine choose_cost hk hα hη hE (by positivity) ?_ ?_
  · refine (h.pair_near g hs p q).trans ?_
    have hh : 2*K ≤ 8*K^2 := by nlinarith only [hk]
    exact (show 2*(K/w^2)*(η/w^2) = 2*K*η/w^4 by ring).le.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hη) (by positivity))
  · intro hu
    have hd := (le_div_iff₀ hw).mp hu
    refine (norm_sub_le _ _).trans ((add_le_add (h.data p q q R hd hR hR).pair
      (g.data p q q R hd hR hR).pair).trans ?_)
    have hh : 6*K ≤ 8*K^2 := by nlinarith only [hk]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hE) (by positivity : 0 ≤ w^4))
        (Real.exp_pos (-(α*(R/w)))).le)
    ring

theorem ColumnMix.cubic_change (p q r : UnitTorus) :
    ‖tripleValue μ F p q r - tripleValue μ G p q r‖ ≤
      (columnCost K α D η E / w^6) * radial (α/8) w (p-q) * radial (α/8) w (r-p) := by
  let R := (dist p q + dist r p)/4
  have hR : 4*R ≤ dist p q + dist r p := by unfold R; linarith
  have he : radial (α/8) w (p-q) * radial (α/8) w (r-p) = Real.exp (-(α*(R/w)/2)) := by
    rw [radial,radial,dist_zero_right,dist_zero_right,← dist_eq_norm,← dist_eq_norm,
      ← Real.exp_add]
    unfold R
    ring_nf
  rw [mul_assoc,he]
  refine choose_cost hk hα hη hE (by positivity) ?_ ?_
  · refine (h.cubic_near g hs p q r).trans ?_
    have hh : 3*K^2 ≤ 8*K^2 := by linarith only [sq_nonneg K]
    exact (show 3*(K/w^2)^2*(η/w^2) = 3*K^2*η/w^6 by ring).le.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hη) (by positivity))
  · intro hu
    have hd := (le_div_iff₀ hw).mp hu
    exact (norm_sub_le _ _).trans ((add_le_add (h.cubic_far p q r hd hR)
      (g.cubic_far p q r hd hR)).trans_eq (by ring))

end Critical.Shield.Alarm.Mass
