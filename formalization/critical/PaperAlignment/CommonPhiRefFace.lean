import PaperAlignment.CommonPhiRefHistory
import PaperAlignment.CommonPhiCapStable

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRefFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {G₂ : KineticMatrix} {h₂ : matrixCube G₂ (1/8)} (g : PhiPlane a h₂ w)
  (t : a.grid.arc j) {ε : ℝ} (he : 0 ≤ ε) (hh : ∀ i k, |Gₐ i k-G₂ i k| ≤ ε)
local notation "α₂" => matrixHeat G₂ h₂
local notation "R" => h.faceValue hj t
local notation "S" => g.faceValue hj t
local notation "τ" => time (-t.val)

theorem ref_identity (z : ℕ → Ω) :
    (R).resolved z - (S).resolved z =
      (R).resolved z * ((((S).bare.V z-(R).bare.V z) +
        ((α₂).L (-t.val) - (α₀).L (-t.val))) * (S).resolved z) := by
  have hb : (S).bare.ref = (R).bare.ref :=
    (g.allowed.phi_formula h₂ (restore W z) j).1.trans
      (h.allowed.phi_formula hₐ (restore W z) j).1.symm
  ext f : 1
  let y := (S).liftR z f
  let L := ((S).bare.V z-(R).bare.V z) + ((α₂).L (-t.val) - (α₀).L (-t.val))
  have hs : (α₂).screened (-t.val) ((S).bare.A z) y = f := ((S).inverse z).apply_inverse f
  have hp : (α₀).screened (-t.val) ((R).bare.A z) y = f - L (y:UnitTorusL2) := by
    rw [screened_apply,Sample.apply,hb] at hs
    rw [screened_apply,Sample.apply,← hs]
    simp only [L,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
    abel
  have hm := ((R).inverse z).inverse_apply y
  rw [hp,map_sub] at hm
  change (R).resolved z f - (y:UnitTorusL2) = (R).resolved z (L y)
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hm).trans (add_comm _ _))

def refScale (a : Gauge W φ m B n) (j : ℕ) (u : ℝ) :=
  let T := time (-u)
  (T/(δ₀)) * ((Allowed.dependence a j + 32/T) * (T/(δ₀)))

include he hh in
theorem ref_resolved (z : ℕ → Ω) :
    ‖(R).resolved z - (S).resolved z‖ ≤ refScale a j t.val * ε := by
  have ht := time_pos (-t.val)
  have hd := (R).pos
  have hp : ‖(S).bare.V z - (R).bare.V z‖ ≤ Allowed.dependence a j*ε := by
    rw [norm_sub_rev]
    exact h.allowed.ref_history hₐ h₂ (restore W z) he hh hj
  have hL : ‖(α₂).L (-t.val) - (α₀).L (-t.val)‖ ≤ 32*ε/τ := by
    have hc := Freeze.corr_sharp hₐ h₂ ht he hh
    rw [time,Screen.corr_radius _ (Real.exp_pos _),Screen.corr_radius _ (Real.exp_pos _),
      Real.log_exp,neg_neg] at hc
    rw [norm_sub_rev]
    exact hc
  rw [h.ref_identity hj g t]
  have hk := (norm_nonneg _).trans hp
  refine (norm_mul_le _ _).trans ((mul_le_mul ((R).bound z)
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_add_le _ _).trans (add_le_add hp hL))
      ((S).bound z) (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_)
  unfold refScale
  ring

include he hh in
theorem ref_mean :
    ‖h.faceMean hj t - g.faceMean hj t‖ ≤ refScale a j t.val * ε := by
  rw [faceMean,faceMean,← integral_sub (h.face_integrable hj t) (g.face_integrable hj t)]
  exact (norm_integral_le_of_norm_le_const
    (.of_forall (h.ref_resolved hj g t he hh))).trans_eq (by rw [measureReal_univ_eq_one,mul_one])

end PhiPlane
end Critical.Shield.Prescribed
