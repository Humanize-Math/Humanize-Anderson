import Critical.SpatialBatch
import Critical.ShortProbeWeights

/-! Summability of the cell weights in the truncated heat probe.
The constant is uniform in the torus mesh width. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

open Metric
def charges (n : ℕ) := 81*(1/((n:ℝ)+1)^6)
def netCost := ∑' n, charges n

theorem charges_sum : Summable charges := by
  have hh := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 6)).comp_injective
    Nat.succ_injective
  simpa only [charges,Function.comp_def,Nat.cast_succ] using hh.mul_left (81:ℝ)

theorem netCost_nn : 0 ≤ netCost := tsum_nonneg (fun _ => by unfold charges; positivity)

theorem polynomial_sum (p : Cover w) (hw : 0 < w) (hu : w ≤ 1) (x : UnitTorus) :
    (∑ i, decay w 10 x (p.center i)) ≤ netCost := by
  classical
  let r (i : Fin p.n) := dist x (p.center i)/w
  let a (i : Fin p.n) := ⌊r i⌋₊
  let s := Finset.univ.image a
  let f (n : ℕ) (i : Fin p.n) := 1/((n:ℝ)+1)^10 *
    (ball (p.center i) (((n:ℝ)+1)*w)).indicator (fun _ => (1:ℝ)) x
  have hn (n : ℕ) (i : Fin p.n) : 0 ≤ f n i := by
    unfold f
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hh (i : Fin p.n) : decay w 10 x (p.center i) ≤ ∑ n ∈ s, f n i := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun n => f n i)
      (fun n _ => hn n i) (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    have he : x ∈ ball (p.center i) (((a i:ℝ)+1)*w) :=
      (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (r i))
    change decay w 10 x (p.center i) ≤ f (a i) i
    unfold f decay
    rw [Set.indicator_of_mem he,mul_one,dist_comm (p.center i) x,add_comm 1]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add
        (Nat.floor_le (div_nonneg dist_nonneg hw.le)) le_rfl) _)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)).trans ?_
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum ?_) (charges_sum.sum_le_tsum s
    (fun n _ => by unfold charges; positivity))
  intro n _
  unfold f charges
  rw [← Finset.mul_sum]
  have hx : 2*((n:ℝ)+1)+1 ≤ 3*((n:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  refine (mul_le_mul_of_nonneg_left ((p.overlap hw hu (by positivity) x).trans
    (pow_le_pow_left₀ (by positivity) hx 4)) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem decay_move (hw : 0 < w) (x y : UnitTorus) :
    decay w 10 x y * decay w 10 0 y ≤ decay w 10 0 x := by
  have h₀ : 1+dist x 0/w ≤ (1+dist y x/w)*(1+dist y 0/w) := by
    have hh := div_le_div_of_nonneg_right (dist_triangle x y 0) hw.le
    rw [dist_comm x y,add_div] at hh
    linarith only [hh,mul_nonneg (by positivity : 0 ≤ dist y x/w)
      (by positivity : 0 ≤ dist y 0/w)]
  unfold decay
  rw [one_div_mul_one_div,← mul_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) h₀ _)

open OffBall.Source in
theorem moved_weight (hw : Small w) (hk : 0 < κ) (x y : UnitTorus) :
    Real.exp (radial x w κ y) * weight₁₀ w y ≤
      OffBall.Source.loss (2*κ/3) * decay w 10 0 x := by
  have hp := hw.pos
  have hh : Real.exp (radial x w κ y) ≤ edge (2*κ/3) w y x := by
    apply Real.exp_le_exp.mpr
    exact (neg_le_neg (screeningDistanceWeight_bounds x y hp hw.unit hk.le).1).trans_eq
      (by ring)
  have he : edge (2*κ/3) w y x ≤ OffBall.Source.loss (2*κ/3)*decay w 10 x y := by
    refine (edge_polynomial (by positivity) hp y x).trans ?_
    apply mul_le_mul_of_nonneg_left _ (loss_nonneg _)
    change ((1+dist y x/w)^16)⁻¹ ≤ 1/(1+dist y x/w)^10
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by decide : 10 ≤ 16))
  have hl := loss_nonneg (2*κ/3)
  have hv : weight₁₀ w y ≤ decay w 10 0 y :=
    div_le_self (decay_pos hp _ _ _).le (by norm_num)
  refine (mul_le_mul (hh.trans he) hv (weight_pos hp _).le
    (mul_nonneg hl (decay_pos hp _ _ _).le)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (decay_move hp x y) hl

end Critical.Shield.Spatial
