import Critical.TransitArcDropMixed
import Critical.FastDropSlices
import Critical.AlarmMassImpact

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
open Shield.Alarm Shield.Alarm.Mass Seed Modes
set_option maxHeartbeats 210000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMediumOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a : Coordinates.Kinetic} {s t w δ : ℝ} {D : Modes.Kinetic}
  {G : KineticMatrix} {hG : matrixCube G (1/8)} {ha : ‖a‖ ≤ 1/8}

def crossHeat (ha : ‖a‖ ≤ 1/8) := matrixHeat _ (Trajectory.Body.cube (0,0,a) ha)

theorem Secure.cross_medium (h : Secure d t a (t/δ)) (hd : 0 < δ)
    (hD : d.ref = D) (z : Ω) :
    ∃ p : Medium (crossHeat h.small) D t δ, p.U = d.V z := by
  have ht := h.positive
  have hl : Screen.Lower (crossHeat h.small) (Screen.form (d.A z)) t δ := by
    intro x
    have hh := h.gap z x
    rw [← inv_div,le_inv_mul_iff₀ (by positivity : 0 < δ/t),screen_eq ht h.small] at hh
    rw [level_eq,Screen.mass]
    exact hh
  obtain ⟨p⟩ := stage d z ht hd hl
  rw [Sample.A,hD] at p
  exact ⟨⟨d.V z,d.symm z,p⟩,rfl⟩

theorem cross_reaction (ht : 0 < t) (hD : d.ref.D = D.D)
    {p : Medium (crossHeat ha) D t δ} (hp : p.U = d.V z) :
    reaction d t a z = p.step.R := by
  have he : IsDomainInverse (addBounded (d.A z) (screen t a)) p.step.R := by
    rw [screen_eq ht ha,Sample.A,hD,← hp]
    exact p.step.eqn
  have hb : ∃ T, IsDomainInverse (addBounded (d.A z) (screen t a)) T := ⟨_,he⟩
  rw [reaction,resolved,dif_pos hb,hb.choose_spec.unique he]

theorem cross_unit (hw : 0 < w) (hD : d.ref.D = (matrixKinetic G hG).D)
    {p : Medium (crossHeat ha) (matrixKinetic G hG) (w^2) δ} (hp : p.U = d.V z) :
    p.state unitVector =
      (refSum (w^2) a 0 : ℂ) • reaction d (w^2) a z unitVector := by
  have he : refSymbol a 0 = 1 := by
    simp [refSymbol,matrixSymbol,matrixForm,periodicFrequency]
  have hs : refSum (w^2) a 0 = 1+correctionSymbol (w^2) 1 := by rw [refSum,refShift,he]
  have hd : Shield.Alarm.diagonal (crossHeat ha) (matrixKinetic G hG) (w^2) (Stay.wave 0) =
      ((1+correctionSymbol (w^2) 1 : ℝ):ℂ) • unitVector :=
    cross_diagonal hG (Trajectory.Body.cube (0,0,a) ha) hw
  rw [show p.state unitVector = _ from p.solve (Stay.wave 0),hd,map_smul,hs,
    cross_reaction (sq_pos_of_pos hw) hD hp]

private theorem cell_smul (b : Cover w) (i : Fin b.n) (l : ℂ) (u : E₀) :
    slice b i (l • u) = l • slice b i u := by
  apply Lp.ext
  filter_upwards [slice_ae b i (l • u),slice_ae b i u,Lp.coeFn_smul l u,
    Lp.coeFn_smul l (slice b i u)] with z hz hu he hi
  rw [hz,hi,Pi.smul_apply,hu]
  by_cases hh : z ∈ b.label ⁻¹' ({i} : Set (Fin b.n))
  · rw [indicator_of_mem hh,indicator_of_mem hh]
    exact he
  · rw [indicator_of_not_mem hh,indicator_of_not_mem hh,smul_zero]

theorem Drop.tile_impact (hw : 0 < w) (b : Cover w) (i : Fin b.n)
    {c f : ℝ → Modes.Sample Ω} {r : ℝ}
    (hD : (f r).ref.D = (matrixKinetic G hG).D) (hD' : (c r).ref.D = (matrixKinetic G hG).D)
    {p q : Medium (crossHeat ha) (matrixKinetic G hG) (w^2) δ}
    (hp : p.U = (f r).V z) (hq : q.U = (c r).V z) :
    tile b c f r (w^2) a i z = impact b i p q := by
  rw [impact,incoming,cross_unit hw hD hp,cross_unit hw hD' hq,cell_smul,map_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,hp,hq]
  rw [← Complex.conj_re,inner_conj_symm]
  unfold tile correction cut quadratic
  ring

end Critical.LinearFlow.Meter
