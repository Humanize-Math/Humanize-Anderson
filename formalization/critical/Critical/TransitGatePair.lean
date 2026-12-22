import Critical.TransitGateRead

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitGatePairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm


variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {s δ N n β L M : ℝ}


variable {Y Y' : Hamiltonian} {Φ K : UnitTorusOperator}

private theorem one_trial (p : Stage Screen.iso Y s δ) (p' : Stage Screen.iso Y' s δ)
    (hd : 0 < δ) (u : UnitTorusL2) :
    (⟪u,p.R u⟫_ℂ).re - (⟪u,p'.R u⟫_ℂ).re ≤
      (⟪Y' ⟨p.R u,p.eqn.inDomain _⟩ - Y ⟨p.R u,p.eqn.inDomain _⟩,p.R u⟫_ℂ).re := by
  let v : UnitTorusDomain := ⟨p.R u,p.eqn.inDomain _⟩
  have he : Local.op Screen.iso Y s v = u := p.eqn.apply_inverse _
  have hx : Local.op Screen.iso Y' s v = u + (Y' v-Y v) := by
    rw [← he,Local.op_apply,Local.op_apply]
    abel
  have hp := p'.square u v
  rw [level_eq,hx,inner_add_left,Complex.add_re] at hp
  change (⟪u,(v:UnitTorusL2)⟫_ℂ).re - _ ≤ (⟪Y' v-Y v,(v:UnitTorusL2)⟫_ℂ).re
  linarith only [hp,mul_nonneg (div_nonneg hd.le p'.pos.le)
    (sq_nonneg ‖(v:UnitTorusL2)-p'.R u‖)]

theorem gate_pair (p : Stage Screen.iso Y s δ) (p' : Stage Screen.iso Y' s δ)
    (hd : 0 < δ) (hm : 0 ≤ M) (hk : Screen.Mask K) (u : UnitTorusL2)
    (he : ∀ v, Y' v = Y v + Screen.correction M s Φ K (v:UnitTorusL2)) :
    let w := ((s:ℂ)⁻¹) • p.R u
    |(⟪u,p.R u⟫_ℂ).re - (⟪u,p'.R u⟫_ℂ).re| ≤
      s^2*(M/s)*(⟪Φ w,K (Φ w)⟫_ℂ).re := by
  intro w
  have hs := p.pos
  have hr : 0 ≤ M/s := div_nonneg hm hs.le
  have hc := one_trial p' p hd u
  rw [he,sub_add_cancel_left,inner_neg_left,Complex.neg_re,← inner_conj_symm
    (Screen.correction M s Φ K (p'.R u)) (p'.R u),Complex.conj_re,
    Screen.correction_inner,Complex.re_ofReal_mul] at hc
  have hh : (⟪u,p'.R u⟫_ℂ).re ≤ (⟪u,p.R u⟫_ℂ).re := by
    linarith only [hc,mul_nonneg hr (hk.nonneg (Φ (p'.R u)))]
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  have hw := one_trial p p' hd u
  rw [he,add_sub_cancel_left,← inner_conj_symm
    (Screen.correction M s Φ K (p.R u)) (p.R u),Complex.conj_re,
    Screen.correction_inner,Complex.re_ofReal_mul] at hw
  refine hw.trans_eq ?_
  unfold w
  rw [map_smul,map_smul,inner_smul_left,inner_smul_right,← Complex.ofReal_inv,
    Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  field_simp
  ring

def faceGreen (b : Sample Z) (s : ℝ) (z : Z) :=
  resolved (Local.op Screen.iso (b.A z) s)

def faceRead (μ : Measure Z) (b : Sample Z) (s : ℝ) : ℝ :=
  (cutoffGreenSymbol s 1)⁻¹^2*((∫ z, (⟪zeroMode,faceGreen b s z zeroMode⟫_ℂ).re ∂μ) -
    cutoffGreenSymbol s 1)

theorem faceGreen_eq {b : Sample Z} {z : Z} (p : Stage Screen.iso (b.A z) s δ) :
    faceGreen b s z = p.R := by
  have h : ∃ U, IsDomainInverse (Local.op Screen.iso (b.A z) s) U := ⟨p.R,p.eqn⟩
  rw [faceGreen,resolved,dif_pos h,h.choose_spec.unique p.eqn]

theorem terminal_read_eq (P : ProbabilityMeasure Z) {q : Plan β}
    (m : Method q.setup) (b : Course (Space Z) m) :
    m.terminalRead P b = faceRead (supply P) (b.pre b.r.k) b.finalTime := by
  unfold terminalRead Course.plainVector faceRead faceGreen
  rw [← Screen.corr_iso (show 0 < b.finalTime from b.r.pos _)]
  rfl

theorem face_int [IsProbabilityMeasure μ] {b : Sample Z}
    (p : ∀ z, Stage Screen.iso (b.A z) s δ) (hd : 0 < δ) :
    Integrable (fun z => (⟪zeroMode,faceGreen b s z zeroMode⟫_ℂ).re) μ := by
  have hm : Measurable (fun z => (p z).R) :=
    b.inverse_measurable (Screen.corr Screen.iso s) (fun z => (p z).eqn)
  simp_rw [fun z => faceGreen_eq (p z)]
  exact Schedule.entry_integrable _ hm (fun z => (p z).inverse_bound hd)

end Critical.Shield.Method

