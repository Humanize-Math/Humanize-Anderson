import Critical.LoopKineticWeight
import Critical.MaskProbeAxes

/-! Exact angular identity for the radial contraction on the full
integer lattice, by signed permutations of the four axes. -/
noncomputable section
namespace Critical.TwoLoop.Return.Kinetic
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 285000
local notation "I" => Grid 4
variable {a b d R τ η ε L ℓ C : ℝ} {Q G H : KineticMatrix}

open Shield.Pulse
variable (m : UnitTorusMollifier)
local notation "p" => periodicFrequency 1
local notation "A" => massiveFrequency 1

private theorem angular_act (r : Axes) (k : I) : p (r.act k) = r.act (p k) := by
  ext i
  simp only [periodicFrequency,gridPoint,Axes.act]
  cases r.2 i <;> simp

private theorem angular_mass (r : Axes) (k : I) : A (r.act k) = A k := by
  rw [massiveFrequency,angular_act,r.act_sq]
  rfl

private theorem angular_weight (ε τ : ℝ) (r : Axes) (k : I) :
    radialWeight m ε τ (r.act k) = radialWeight m ε τ k := by
  simp only [radialWeight,radial,loss,angular_mass]

def angular (m : UnitTorusMollifier) (ε τ : ℝ) (i j : Fin 4) (k : I) :=
  radialWeight m ε τ k * (p k i * p k j / A k)

theorem angular_sum (hz : Summable (lattice m ε τ 1)) (i j : Fin 4) :
    Summable (angular m ε τ i j) := by
  refine Summable.of_norm_bounded _ hz (fun k => ?_)
  have hp := massiveFrequency_pos zero_lt_one k
  have hh (r : Fin 4) : (p k r)^2 ≤ frequency k :=
    Finset.single_le_sum (f := fun m => (p k m)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  rw [Real.norm_eq_abs,angular,abs_mul,abs_of_nonneg (radial_nonneg _ _ _ _)]
  refine (mul_le_of_le_one_right (radial_nonneg _ _ _ _) ?_).trans (radial_major m ε τ k)
  rw [abs_div,abs_of_pos hp,div_le_one hp,abs_mul]
  change _ ≤ 1 + frequency k
  nlinarith only [hh i,hh j,sq_abs (p k i),sq_abs (p k j),sq_nonneg (|p k i|-|p k j|)]

theorem angular_zero (ε τ : ℝ) {i j : Fin 4} (h : i ≠ j) :
    (∑' k, angular m ε τ i j k) = 0 := by
  let r : Axes := (Equiv.refl _,fun l => decide (l=i))
  have hh : (fun k : I => angular m ε τ i j ((r.equiv ℤ) k)) = fun k => -angular m ε τ i j k := by
    funext k
    change angular m ε τ i j (r.act k) = _
    rw [angular,angular_weight,angular_act,angular_mass]
    simp [angular,r,Axes.act,h.symm,neg_div]
  have hm := (r.equiv ℤ).tsum_eq (angular m ε τ i j)
  rw [hh,tsum_neg] at hm
  linarith only [hm]

theorem angular_swap (ε τ : ℝ) (i j : Fin 4) :
    (∑' k, angular m ε τ i i k) = ∑' k, angular m ε τ j j k := by
  let r : Axes := (Equiv.swap i j,fun _ => false)
  rw [← (r.equiv ℤ).tsum_eq (angular m ε τ i i)]
  refine tsum_congr fun k => ?_
  change angular m ε τ i i (r.act k) = _
  rw [angular,angular_weight,angular_act,angular_mass]
  simp [angular,r,Axes.act]

def radialTrace (m : UnitTorusMollifier) (ε τ : ℝ) (k : I) :=
  radialWeight m ε τ k * (frequency k / A k)

theorem angular_diag (hz : Summable (lattice m ε τ 1)) (i : Fin 4) :
    HasSum (radialTrace m ε τ) (4*(∑' k, angular m ε τ i i k)) := by
  have h (j : Fin 4) : HasSum (angular m ε τ j j) (∑' k, angular m ε τ i i k) := by
    rw [angular_swap m ε τ i j]
    exact (angular_sum m hz j j).hasSum
  have hh : HasSum (radialTrace m ε τ) (∑ _ : Fin 4, ∑' k, angular m ε τ i i k) := by
    refine (hasSum_sum (s := Finset.univ) (fun j _ => h j)).congr_fun fun k => ?_
    simp only [radialTrace,frequency,periodicFrequency,squareSum,angular,sq,Finset.mul_sum,Finset.sum_div]
  simpa using hh

theorem angular_trace (hz : Summable (lattice m ε τ 1)) (H : KineticMatrix) :
    HasSum (fun k => radialWeight m ε τ k * (tangent H k / A k))
      (H.trace/4 * (∑' k, radialTrace m ε τ k)) := by
  let Z := ∑' k, radialTrace m ε τ k
  have hh (i j : Fin 4) : HasSum (angular m ε τ i j) (if i = j then Z/4 else 0) := by
    by_cases h : i = j
    · subst j
      have hd : Z = 4*(∑' k, angular m ε τ i i k) := (angular_diag m hz i).tsum_eq
      rw [if_pos rfl,hd,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      exact (angular_sum m hz i i).hasSum
    rw [if_neg h,← angular_zero m ε τ h]
    exact (angular_sum m hz i j).hasSum
  have hc : (∑ i, ∑ j, H i j * (if i=j then Z/4 else 0)) = H.trace/4 * Z := by
    simp [mul_ite,Matrix.trace,← Finset.sum_mul]
    ring
  change HasSum _ (H.trace/4 * Z)
  rw [← hc]
  refine (hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ =>
      (hh i j).mul_left (H i j)).congr_fun fun k => ?_
  simp only [tangent,matrixForm,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold angular
  ring

end Critical.TwoLoop.Return.Kinetic
