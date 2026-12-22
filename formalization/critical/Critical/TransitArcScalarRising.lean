import Critical.TransitArcScalarMovement
import Critical.TransitArcLoopAge

noncomputable section
namespace Critical.Tangent.Cubic.Ordered
open PAM4D FixedMass MeasureTheory Modes Filter Topology Set
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {ι : Type} [Fintype ι]
variable {s r y A D : ℝ} (p q : ι → I)
open Shield.Alarm.Mass (radiusTime pos)
open Warm (leg leg_pos)
open Feed (Rising Each relativeJumps)

theorem tube_down (ht : s ≤ y) : tube y p q ≤ tube s p q := by
  have he (k : I) : leg y k ≤ leg s k := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [ht]) (squareSum_nonneg _))
  exact Finset.prod_le_prod (fun _ _ => mul_nonneg (leg_pos _ _).le (leg_pos _ _).le)
    (fun j _ => mul_le_mul (he _) (he _) (leg_pos _ _).le (leg_pos _ _).le)

def grow (A D r t : ℝ) := 4 * (A + D * Real.exp (r-t))

def target (p q : ι → I) (A D r t : ℝ) :=
  width (radiusTime t) (Fintype.card ι) * grow A D r t / tube (radiusTime t) p q

theorem grow_pos (ha : 0 < A) (hd : 0 ≤ D) (r t : ℝ) : 0 < grow A D r t := by
  unfold grow
  positivity

theorem target_scaled (hn : 3 ≤ Fintype.card ι) (A D r t : ℝ) :
    target p q A D r t / Real.exp t =
      ((radiusTime t)^(Fintype.card ι-3) * (4*(A*Real.exp t+D*Real.exp r))) /
      tube (radiusTime t) p q := by
  have he : width (radiusTime t) (Fintype.card ι) =
      (radiusTime t)^(Fintype.card ι-3)*radiusTime t := by
    have ht := pos t
    rw [width,div_eq_iff (by positivity : (radiusTime t)^2 ≠ 0),← pow_succ,← pow_add]
    congr 1
    omega
  rw [target,he,grow,Real.exp_sub,div_right_comm]
  congr 1
  unfold radiusTime
  field_simp
  ring

theorem target_rising (hn : 3 ≤ Fintype.card ι) (ha : 0 < A) (hd : 0 ≤ D) (r : ℝ) :
    Rising (target p q A D r) := by
  refine ⟨fun u => div_pos (mul_pos (width_pos (pos u) _) (grow_pos ha hd _ _))
    (tube_pos _ _ _),?_⟩
  intro t y hu
  have he : radiusTime t ≤ radiusTime y :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hu) _
  dsimp only
  rw [target_scaled p q hn,target_scaled p q hn]
  have ht := pos t
  have hy := pos y
  refine (div_le_div_of_nonneg_right ?_ (tube_pos (radiusTime t) p q).le).trans
    (div_le_div_of_nonneg_left (by positivity) (tube_pos (radiusTime y) p q) (tube_down p q he))
  refine mul_le_mul (pow_le_pow_left₀ ht.le he _) ?_ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) ha.le) le_rfl) (by norm_num)

end Critical.Tangent.Cubic.Ordered
