import PaperAlignment.CommonPhiVaryPath
import PaperAlignment.CommonPhiVaryStrict

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryIncrementFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix RollingNoise.Six
open scoped ContinuousMap
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j ≤ a.grid.k)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {θ l : ℕ → ℝ} {y : ℕ → State} (hl : Tendsto l atTop (𝓝 L)) (hy : Tendsto y atTop (𝓝 x))
  (ht : Tendsto θ atTop (𝓝[≠] (0:ℝ))) (hx : 0 < x.2.1)

variable {H : ℕ → KineticMatrix} {hH : ∀ i, matrixCube (H i) (1/8)} (c : PhiPlane a hₐ (input L x))
  (d : ∀ i, PhiPlane a (hH i) (Prescribed.ray (l i) (y i) v (θ i)))
  (e : ∀ i, PhiPlane a (hH i) (input (l i) (y i)))

include hj c in
theorem moving_increments {X : ℝ} (p : a.Account X)
    (hh : Chord θ (fun i => Prescribed.ray (l i) (y i) v (θ i)) (fun i => input (l i) (y i)) (input L x) (direction x v))
    (hcost : ∀ᶠ i in atTop, dist (Prescribed.ray (l i) (y i) v (θ i)) (input (l i) (y i)) ≤ |θ i| * speed x v) :
    let Y := Real.exp (Gauge.historyExponent m*n)
    ∀ᶠ i in atTop, ∃ M : (ℕ → Ω) → ℝ, MemLp M 2 P₀ ∧
      (∀ z, ‖(d i).phase j (restore W z) - (e i).phase j (restore W z)‖ ≤ |θ i| * M z) ∧
      (∫ z, M z ^ 2 ∂P₀) ≤ Y^2 * X^14 * speed x v ^ 2 := by
  intro Y
  have hscale := c.toPosition.scale_window.choose_spec
  have hr := hscale.2.2
  refine Filter.Eventually.mono ((hh.fst.eventually hr).and
    ((hh.snd.eventually hr).and (hcost.and hh.ne))) ?_
  intro i hi
  have ha := hi.1
  have hb := hi.2.1
  have hd := hi.2.2.1
  have h₀ := hi.2.2.2
  let k := (d i).toPosition
  let g := (e i).toPosition
  let D := Position.charge X k g
  have hcharge := Position.charge_second p k g hscale.1 hscale.2.1 (ha k) (hb g)
  have hi₀ := hcharge.1
  have hb := hcharge.2
  have hm : Measurable D :=
    measurable_const.add (measurable_const.mul
      (((φ.measurable_sample (Seed.copy W 0) k.data.i.ε).sub
        (φ.measurable_sample (Seed.copy W 0) g.data.i.ε)).norm))
  have hi' : MemLp D 2 P₀ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi₀
  let M z := (Y / |θ i|) * D z
  refine ⟨M,hi'.const_mul _,?_,?_⟩
  · intro z
    unfold M
    rw [← mul_assoc,show |θ i| * (Y/|θ i|) = Y by field_simp]
    exact Position.phiCoversHistory p k g (hH i) hj (restore W z)
  · have hh : (∫ z, D z ^ 2 ∂P₀) ≤ X^14 * (|θ i| * speed x v)^2 :=
      hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd _) (by positivity))
    unfold M
    simp_rw [mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
    have ht' := abs_ne_zero.mpr h₀
    field_simp
    simp only [mul_pow,sq_abs]
    ring

theorem moving_affine (i j : ℕ) :
    principal ((d i).stage j).ref = principal ((e i).stage j).ref + θ i • Lens.jet v := by
  obtain ⟨hg,he⟩ := (e i).allowed.phiSymbol (hH i) j
  obtain ⟨hg',he'⟩ := (d i).allowed.phiSymbol (hH i) j
  change matrixCube (G (y i+θ i • v)) (1/8) at hg'
  have hu := Exposure.affine_principal (y i) v (θ i) hg hg'
  ext f : 1
  apply_fun (fun U : Operator => U f) at hu
  rw [ContinuousLinearMap.add_apply,principal_apply,principal_apply] at hu
  rw [ContinuousLinearMap.add_apply,principal_apply,principal_apply,stage,stage,he',he]
  exact hu

#print axioms moving_increments
end PhiPlane
end Critical.Shield.Prescribed
