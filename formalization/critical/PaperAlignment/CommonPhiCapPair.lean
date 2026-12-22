import PaperAlignment.CommonPhiCapRange

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCapPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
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

variable {u : Input} (g : PhiPlane a hₐ u) (t : a.grid.arc j)
local notation "R" => h.faceValue hj t
local notation "S" => g.faceValue hj t
local notation "τ" => time (-t.val)
local notation "D₀" => q.setup.potential/a.startTime

private theorem jet_matrix (x y : State) (hx : matrixCube (G x) (1/8))
    (hy : matrixCube (G y) (1/8)) (v : UnitTorusDomain) :
    (matrixKinetic (G x) hx).D v - (matrixKinetic (G y) hy).D v = kineticJet (x-y) v := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_sub,lp.coeFn_sub,Pi.sub_apply,matrixKinetic_repr,matrixKinetic_repr,
    kineticJet_repr,← sub_mul,← Complex.ofReal_sub]
  congr 2
  simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [G,Matrix.of_apply,Prod.snd_sub,Pi.sub_apply]
  ring

theorem face_pair_identity (z : ℕ → Ω) :
    (S).resolved z - (R).resolved z =
      (S).resolved z * ((R).insertion z (w.2.1-u.2.1) +
        ((R).bare.V z - (S).bare.V z) * (R).resolved z) := by
  obtain ⟨hw,hw'⟩ := h.allowed.phiSymbol hₐ j
  obtain ⟨hu,hu'⟩ := g.allowed.phiSymbol hₐ j
  change (R).bare.ref.D = _ at hw'
  change (S).bare.ref.D = _ at hu'
  ext f : 1
  let y := (R).liftR z f
  let L := (R).insertion z (w.2.1-u.2.1) + ((R).bare.V z - (S).bare.V z) * (R).resolved z
  have he : (α₀).screened (-t.val) ((R).bare.A z) y = f := ((R).inverse z).apply_inverse f
  have hh : (α₀).screened (-t.val) ((S).bare.A z) y = f - L f := by
    rw [screened_apply,Sample.apply,hw'] at he
    rw [screened_apply,Sample.apply,hu']
    unfold L
    rw [ContinuousLinearMap.add_apply,Exposure.insertion_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.sub_apply,← jet_matrix w.2.1 u.2.1 hw hu]
    change _ = f - (((matrixKinetic (G w.2.1) hw).D y - (matrixKinetic (G u.2.1) hu).D y) + ((R).bare.V z y - (S).bare.V z y))
    rw [← he]
    abel
  have hm := ((S).inverse z).inverse_apply y
  rw [hh,map_sub] at hm
  change (S).resolved z f - (y:UnitTorusL2) = (S).resolved z (L f)
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hm).trans (add_comm _ _))

theorem face_pair_bound (z : ℕ → Ω) :
    ‖(S).resolved z - (R).resolved z‖ ≤ (τ/(δ₀)) *
      (8*‖kinetic (w.2.1-u.2.1)‖ * (1+(1+τ*(D₀))/(δ₀)) +
        ‖extended a hₐ j u z - extended a hₐ j w z‖ * (τ/(δ₀))) := by
  have ht := time_pos (-t.val)
  have hd := (R).pos
  have hp : ‖(R).bare.V z‖ ≤ D₀ := h.allowed.phiBounded hₐ hj (restore W z)
  rw [h.face_pair_identity hj g t]
  refine (norm_mul_le _ _).trans (mul_le_mul ((S).bound z)
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) (div_nonneg ht.le hd.le))
  · exact ((R).insertion_bound z _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp ht.le)) hd.le)) (by positivity))
  rw [extended,extended,dif_pos g,dif_pos h,norm_sub_rev (g.phase j (restore W z))]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((R).bound z) (norm_nonneg _))

end PhiPlane
end Critical.Shield.Prescribed
