import Critical.TransitArcCellChord
import Critical.TransitArcCellRapid
import Critical.SeedPrincipal

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcCellWideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

private theorem energy_column {u v : E₀} {b : Grid 4 → ℝ}
    (hv : ∀ k, (torusOperatorFourierBasis 1).repr v k =
      (b k : ℂ) * (torusOperatorFourierBasis 1).repr u k) :
    HasSum (fun k : Grid 4 => b k * ‖(torusOperatorFourierBasis 1).repr u k‖^2)
      (⟪v,u⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hh : HasSum (fun k : Grid 4 => ⟪e v k,e u k⟫_ℂ)
      ⟪e v,e u⟫_ℂ := lp.hasSum_inner _ _
  rw [← e.inner_map_map v u]
  apply (hh.mapL Complex.reCLM).congr_fun
  intro k
  change _ = (⟪e v k,e u k⟫_ℂ).re
  rw [show e v k = (b k : ℂ) • e u k from hv k,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  exact congrArg (_ * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e u k))

theorem cell_principal (hG : matrixCube G (1/8)) (hp : matrixCube G (1/16)) :
    Seed.Principal (matrixKinetic G hG) := by
  intro u
  have hc := energy_column (u := (u : E₀)) (b := massiveFrequency 1)
    (bareDomainOperator_repr (1:ℝ) u)
  have he := energy_column (u := (u : E₀)) (b := matrixSymbol G) (matrixKinetic_repr hG u)
  refine hasSum_le (fun k => ?_) (hc.mul_left (3/4)) he
  rw [← mul_assoc]
  have hw : massiveFrequency 1 k = 1+frequency k := rfl
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hw,(abs_le.mp (hp.bound (by norm_num) k)).1]) (sq_nonneg _)

theorem cell_secure (ht : 0 < t) (ha : ‖a‖ ≤ 1/8)
    (hG : matrixCube G (1/8)) (hp : matrixCube G (1/16))
    (hr : d.ref.D = (matrixKinetic G hG).D) (hv : ∀ z, t*‖d.V z‖ ≤ 1/4) :
    Secure d t a (t/(1/4)) := by
  have hg := Trajectory.Body.cube (0,0,a) ha
  have hh := Screen.initial_free (a:=matrixHeat _ hg) ht hg.upper
  refine ⟨ht,ha,by positivity,?_⟩
  intro z u
  have he := hh u
  have hl := cell_principal hG hp u
  rw [← hr] at hl
  have hb : ‖d.V z‖ ≤ (1/4)/t := (le_div_iff₀ ht).mpr (by rw [mul_comm];exact hv z)
  have hu : |(⟪d.V z (u:E₀),(u:E₀)⟫_ℂ).re| ≤ (1/4)/t*‖(u:E₀)‖^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((d.V z).le_of_opNorm_le hb _) (norm_nonneg _)
  rw [← inv_mul_le_iff₀ (by positivity : 0 < t/(1/4)),inv_div,screen_eq ht ha]
  change (1/4)/t*‖(u:E₀)‖^2 ≤
    (⟪d.ref.D u + d.V z (u:E₀) + Screen.corr (matrixHeat _ hg) t (u:E₀),(u:E₀)⟫_ℂ).re
  rw [inner_add_left,inner_add_left,Complex.add_re,Complex.add_re]
  rw [show (1/2)/t = 2*((1/4)/t) by ring] at he
  linarith only [he,hl,(abs_le.mp hu).1]

end Critical.LinearFlow.Meter
