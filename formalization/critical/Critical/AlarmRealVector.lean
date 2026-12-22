import Critical.AlarmOrigin
import FixedMass.PhysicalInverseLocalReality

/-! A strict loss of positivity is witnessed by a real trial direction.
This makes it legitimate to select a profile in real Euclidean L² when
the torus domain and the initial Rayleigh test are complex. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000

def Reflects (A : Hamiltonian) : Prop :=
  ∀ u, A (unitTorusDomainConjugation u) = unitTorusL2Conjugation (A u)

private theorem conjugate (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation f) k =
      conj ((torusOperatorFourierBasis 1).repr f (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    torusOperatorFourierBasis_apply,← inner_unitTorusL2Conjugation,
    unitTorusL2Conjugation_mode,neg_neg]

private theorem even_symbol (G : KineticMatrix) (k : Grid 4) :
    matrixSymbol G (-k) = matrixSymbol G k := by
  simp only [matrixSymbol,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
    mul_neg,neg_mul,neg_neg]


theorem Course.Origin.reflects {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
    {p : Course (Space Ω) m} (h : p.Origin W φ L B) (k : ℕ) (ω : Space Ω)
    {t : ℝ} (ht : 0 < t) : Reflects (Local.op p.a ((p.pre k).A ω) t) := by
  obtain ⟨G,hG,hk,ha⟩ := h.reference k
  let d := matrixKinetic G hG
  have hh (u) : unitTorusL2Conjugation (d.G u) = d.G (unitTorusL2Conjugation u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext j
    unfold d matrixKinetic
    rw [conjugate,symbolGreen_repr,symbolGreen_repr,conjugate,even_symbol,map_mul,
      map_inv₀,Complex.conj_ofReal]
  have hc (u) : Screen.corr p.a t (unitTorusL2Conjugation u) =
      unitTorusL2Conjugation (Screen.corr p.a t u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext j
    rw [ha,Screen.corr_repr _ ht,conjugate,conjugate,Screen.corr_repr _ ht,
      map_mul,Complex.conj_ofReal]
    simp only [matrixHeat,even_symbol]
  intro u
  rw [Local.op_apply,Local.op_apply,Sample.apply,Sample.apply,map_add,map_add,h.real k ω,
    show (p.pre k).ref.D = d.D from hk]
  change d.D (unitTorusDomainConjugation u) + (p.pre k).V ω (unitTorusL2Conjugation u) +
    Screen.corr p.a t (unitTorusL2Conjugation u) = _
  rw [hc]
  congr 2
  have he : unitTorusDomainConjugation u =
      ⟨d.G (unitTorusL2Conjugation (d.D u)),d.inv.inDomain _⟩ := by
    apply Subtype.ext
    change unitTorusL2Conjugation u = d.G (unitTorusL2Conjugation (d.D u))
    rw [← hh,d.inv.inverse_apply]
  rw [he]
  exact d.inv.apply_inverse _

namespace Reflects
variable {A : Hamiltonian} (h : Reflects A) {S : Set UnitTorus} {t D : ℝ}

def loss (A : Hamiltonian) (t D : ℝ) (u : UnitTorusDomain) :=
  t*(⟪A u,(u:UnitTorusL2)⟫_ℂ).re - D*‖(u:UnitTorusL2)‖^2

private theorem para (u v : UnitTorusDomain) :
    loss A t D (u+v) + loss A t D (u-v) = 2*loss A t D u + 2*loss A t D v := by
  have hh := parallelogram_law_with_norm ℂ (u:UnitTorusL2) v
  simp only [loss,Submodule.coe_add,Submodule.coe_sub,map_add,map_sub,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,Complex.add_re,Complex.sub_re]
  linarith only [congrArg (fun r => D*r) hh]

include h in
private theorem same (u : UnitTorusDomain) : loss A t D (unitTorusDomainConjugation u) =
    loss A t D u := by
  change t*(⟪A (unitTorusDomainConjugation u),unitTorusL2Conjugation u⟫_ℂ).re -
    D*‖unitTorusL2Conjugation u‖^2 = _
  rw [h u,inner_unitTorusL2Conjugation,Complex.conj_re]
  have he := inner_unitTorusL2Conjugation u u
  have hh : ‖unitTorusL2Conjugation u‖^2 = ‖(u:UnitTorusL2)‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact (congrArg Complex.re he).trans (Complex.conj_re _)
  rw [hh]
  rfl

include h in
theorem real_loss {u : UnitTorusDomain} (hu : Screen.Supported u S)
    (he : loss A t D u < 0) :
    ∃ v : UnitTorusDomain, Screen.Supported v S ∧ unitTorusL2Conjugation v = v ∧
      loss A t D v < 0 := by
  let z := unitTorusDomainConjugation u
  have hz : Screen.Supported z S := by
    filter_upwards [hu,unitTorusL2Conjugation_coe u] with x hx hxe
    intro h₀
    change unitTorusL2Conjugation u x = 0
    rw [hxe,hx h₀,map_zero]
  have hj : unitTorusL2Conjugation z = u := unitTorusL2Conjugation_involutive _
  by_cases hp : loss A t D (u+z) < 0
  · refine ⟨u+z,Local.supported_add hu hz,?_,hp⟩
    rw [Submodule.coe_add,map_add,hj,add_comm]
    rfl
  have hm : loss A t D (u-z) < 0 := by
    have hh := para (A := A) (t := t) (D := D) u z
    have hi : loss A t D z = loss A t D u := h.same u
    linarith only [hh,hi,hp,he]
  refine ⟨Complex.I • (u-z), Local.supported_smul (Local.supported_sub hu hz) _,?_,?_⟩
  · rw [Submodule.coe_smul_of_tower,Submodule.coe_sub,unitTorusL2Conjugation_smul,map_sub,hj,
      Complex.conj_I,neg_smul,← smul_neg,neg_sub]
    rfl
  · simpa only [loss,Submodule.coe_smul_of_tower,map_smul,inner_smul_left,inner_smul_right,
      Complex.conj_I,← mul_assoc,neg_mul,mul_neg,Complex.I_mul_I,neg_neg,one_mul,norm_smul,Complex.norm_I]
      using hm

end Reflects

variable {a : RealAxis.HeatSymbol} {A : Hamiltonian} {t δ : ℝ} {y : UnitTorus}

theorem real_low {w : ℝ} (hw : 0 < w) (hd : 0 < δ) (hc : Reflects (Local.op a A t))
    (h : Screen.rayleigh a (Screen.form A) t (testing w y) ≤ 7*δ) :
    ∃ p : Low a A t (4/3*δ) (testing w y), unitTorusL2Conjugation p.u = p.u := by
  obtain ⟨p⟩ := low (a := a) (A := A) (t := t) (δ := 5/4*δ) (y := y) hw
    (by linarith only [h,hd])
  have he : Reflects.loss (Local.op a A t) t (6*(4/3*δ)) p.u < 0 := by
    rw [Reflects.loss,← level_eq,p.unit]
    linarith only [p.energy,hd]
  obtain ⟨u,hu,hr,hl⟩ := hc.real_loss p.support he
  have hn : 0 < ‖(u:UnitTorusL2)‖ := norm_pos_iff.mpr (by
    intro hz
    rw [Reflects.loss,hz,inner_zero_right,Complex.zero_re,norm_zero] at hl
    norm_num at hl)
  let c := ‖(u:UnitTorusL2)‖⁻¹
  have hunit : ‖(((c:ℂ) • u : UnitTorusDomain):UnitTorusL2)‖ = 1 := by
    rw [Submodule.coe_smul_of_tower,norm_smul,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ c from (inv_pos.mpr hn).le),inv_mul_cancel₀ hn.ne']
  have en : t * Screen.level a (Screen.form A) t ((c:ℂ) • u) ≤ 6*(4/3*δ) := by
    rw [level_eq,Submodule.coe_smul_of_tower,map_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    rw [Reflects.loss] at hl
    unfold c
    field_simp
    rw [div_le_iff₀ (mul_pos hn hn)]
    linarith only [hl]
  refine ⟨⟨_,Local.supported_smul hu _,hunit,en⟩,?_⟩
  change unitTorusL2Conjugation (((c:ℂ) • u:UnitTorusDomain):UnitTorusL2) =
    (((c:ℂ) • u:UnitTorusDomain):UnitTorusL2)
  rw [Submodule.coe_smul_of_tower,unitTorusL2Conjugation_smul,Complex.conj_ofReal,hr]

end Critical.Shield.Alarm

