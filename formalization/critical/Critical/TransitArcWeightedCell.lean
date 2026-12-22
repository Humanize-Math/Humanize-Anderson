import Critical.TransitArcShellSmooth

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcWeightedCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcWeightedCellTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w κ : ℝ} {x y : UnitTorus} {b : Seed.Cover w}


variable {W : Fin b.n → ℝ}

def CellDecay (b : Seed.Cover w) (M : Op) (κ A : ℝ) (W : Fin b.n → ℝ) : Prop :=
  ∀ i j, ∀ {u v : H}, Inside u (b.center i) w → Inside v (b.center j) w →
    ‖⟪M u,v⟫_ℂ‖ ≤ (A*W i)*Real.exp (-κ*(dist (b.center i) (b.center j)/w))*‖u‖*‖v‖

theorem CellDecay.next (h : CellDecay b M κ A W) (ha : 0 ≤ A) (hW : ∀ i, 0 ≤ W i)
    (hw : 0 < w) (hc : 0 < κ) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    CellDecay b (bracket (shift k) M) (κ/2) (128*w*A*(2+2/κ)) W := by
  intro i j
  let x := b.center i
  let y := b.center j
  have hh : 0 ≤ A*W i := mul_nonneg ha (hW i)
  let X := A*W i
  have hx : 0 ≤ X := hh
  rw [show 128*w*A*(2+2/κ)*W i = 128*w*X*(2+2/κ) by unfold X;ring]
  intro f g hf hg
  change ‖⟪bracket (shift k) M f,g⟫_ℂ‖ ≤
    128*w*X*(2+2/κ)*Real.exp (-(κ/2)*(dist x y/w))*‖f‖*‖g‖
  have hwi := hW i
  have hk' : squareSum (periodicFrequency 1 (-k)) ≤ 128 := by
    simpa only [squareSum,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
      mul_neg,neg_sq] using hk
  have hy : Inside g x (w+dist x y) := by
    filter_upwards [hg] with z hz
    intro he
    exact hz (fun h => he (show dist z x ≤ w+dist x y from (dist_triangle z y x).trans
      (add_le_add h (dist_comm y x).le)))
  rw [shifted_pair k x]
  have hp := deviation_norm (-k) hk' (add_nonneg hw.le dist_nonneg) hy
  have h₁ := (h i j (deviation_inside k hf) hg).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (deviation_norm k hk hw.le hf)
      (by positivity)) (norm_nonneg _))
  have h₂ : ‖⟪M f,deviation (-k) x g⟫_ℂ‖ ≤
      X*Real.exp (-κ*(dist x y/w))*‖f‖*(128*(w+dist x y)*‖g‖) := by
    have he : Inside (deviation (-k) x g) y w := by
      filter_upwards [hg,deviation_ae (-k) x g] with z hz he hh
      rw [he,hz hh,mul_zero]
    exact (h i j hf he).trans (mul_le_mul_of_nonneg_left hp (by positivity))
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have hu := shell_absorb (div_nonneg (dist_nonneg (x:=x) (y:=y)) hw.le) hc
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 128*w*X*‖f‖*‖g‖ by positivity)).trans_eq (by ring))
  apply le_of_eq
  field_simp
  ring

end Critical.Trajectory.FirstContact.Outer.Modulation
