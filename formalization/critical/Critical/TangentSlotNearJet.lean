import Critical.TangentSlotNearNested
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance slotNearJetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "U" => UnitTorusDomain
local notation "H" => UnitTorusL2
variable {r s B E P : ℝ} {x y : UnitTorus} {Q : KineticMatrix}
    {u v : U} {f g : H}

open Trajectory Trajectory.Body Method.Vary


private theorem jet_scaled_aux (a : Body) {t : ℝ}
    (hQ : matrixCube (G (t • a)) (1/8)) (hI : matrixCube 1 (1/8)) (u : U) :
    (t:ℂ) • kineticJet a u = (matrixKinetic (G (t • a)) hQ).D u -
      (matrixKinetic 1 hI).D u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_sub,map_smul,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,
    matrixKinetic_repr,matrixKinetic_repr,kineticJet_repr,← sub_mul,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_sub,← Complex.ofReal_mul]
  have e : matrixSymbol (G (t • a)) k - matrixSymbol 1 k =
      t*(matrixSymbol (G a) k - matrixSymbol 1 k) := by
    simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [G,Matrix.of_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e]

/-- Off-diagonal decay for a signed anisotropic kinetic derivative.
Both matrix forms used in the estimate are uniformly elliptic. -/
theorem jet_scaled (a : Body) {J : ℝ} (hJ : 0 < J)
    (ht₀ : 0 < s) (hsmall : s ≤ r^2) (hr : 0 < r) (hr' : 9*(256*r) ≤ 1)
    (hp : 1 ≤ P) (hE : E ≤ 1) (hu : ‖(u:H)‖ ≤ P/s)
    (hu' : 2*‖torusFreeGenerator 1 u‖ ≤ P/s^2) (hv' : 2*‖torusFreeGenerator 1 v‖ ≤ P/s^2)
    (hf : Alarm.Inside f x r) (hg : Alarm.Inside g y r)
    (ht : ‖(u:H)-f‖ ≤ E/s) (hs : ‖(v:H)-g‖ ≤ E/s)
    (hd : 32769*r < dist x y) :
    ‖⟪kineticJet a u,(v:H)⟫_ℂ‖ ≤
      16*(J+‖kinetic a‖)*((24*ringGain^2+2)*P^2*Real.sqrt E/s^3) := by
  let t := (8*(J+‖kinetic a‖))⁻¹
  have ht' : 0 < t := by unfold t;positivity
  have hI : matrixCube 1 (1/8) := by intro i j;rw [sub_self,abs_zero];norm_num
  have hQ : matrixCube (G (t • a)) (1/8) := by
    apply cube
    rw [map_smul,norm_smul,Real.norm_of_nonneg ht'.le]
    unfold t
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have he : ‖⟪(t:ℂ) • kineticJet a u,(v:H)⟫_ℂ‖ ≤ ((24*ringGain^2+2)*P^2*Real.sqrt E/s^3) + ((24*ringGain^2+2)*P^2*Real.sqrt E/s^3) := by
    rw [jet_scaled_aux a hQ hI,inner_sub_left]
    exact (norm_sub_le _ _).trans (add_le_add (form_scaled hQ hr hr' ht₀ hsmall hp hE hu hu' hv' hf hg ht hs hd)
      (form_scaled hI hr hr' ht₀ hsmall hp hE hu hu' hv' hf hg ht hs hd))
  rw [inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht'.le,
    show t = (8*(J+‖kinetic a‖))⁻¹ from rfl,inv_mul_le_iff₀ (by positivity)] at he
  exact he.trans_eq (by ring)

end Critical.Shield.Rings
