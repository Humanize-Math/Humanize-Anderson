import Critical.AlarmCellLimits

/-! Exact finite testing in the anisotropic medium. No regularity of
the test vector is needed, since the free part can act on the output
of the final inverse. Each added cell is evaluated on the distorted
test from the earlier inverse. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

namespace Medium
variable {a : RealAxis.HeatSymbol} {d : Kinetic} {r δ : ℝ} (p : Medium a d r δ)

include p in
theorem corrected_heat (x : UnitTorusL2) :
    Mass.green a r (Screen.corr a r x) = Mass.heat a r x := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [Mass.green_repr a p.step.pos, Screen.corr_repr a p.step.pos,
    Mass.heat_repr a p.step.pos,← mul_assoc,← Complex.ofReal_mul,
    cutoffGreenSymbol_mul_correctionSymbol p.step.pos (a.pos k)]

theorem distort (k : UnitTorusL2) (u : UnitTorusDomain) :
    ⟪p.state k,d.D u + p.U u + Screen.corr a r u⟫_ℂ =
      ⟪k,d.D u + Screen.corr a r u⟫_ℂ := by
  have he : p.step.R (d.D u + p.U u + Screen.corr a r u) = (u:UnitTorusL2) :=
    p.step.eqn.inverse_apply u
  rw [state,inner_sub_left,p.R_symm,he,p.symm]
  simp only [inner_add_right]
  abel

theorem heat_test (hd : d.D = a.D) (k x : UnitTorusL2) :
    ⟪p.state k-k,Screen.corr a r x⟫_ℂ = ⟪k,p.effective (Mass.heat a r x)⟫_ℂ := by
  have hi : IsDomainInverse a.D d.G := hd ▸ d.inv
  have hj := Mass.inverse a hi (t := r)
  let y := Screen.corr a r x
  let v : UnitTorusDomain := ⟨Mass.green a r y,hj.inDomain _⟩
  have he : diagonal a d r v = y := by
    rw [diagonal,hd]
    exact hj.apply_inverse _
  rw [← p.corrected_heat x]
  change ⟪p.state k-k,y⟫_ℂ = ⟪k,p.effective (v:UnitTorusL2)⟫_ℂ
  rw [p.act,p.solve v,he,inner_neg_right,← p.symm,← p.R_symm]
  simp only [state,sub_right_comm,sub_self,zero_sub,inner_neg_left]

theorem tested (hd : d.D = a.D) (k : UnitTorusL2) (u : UnitTorusDomain) :
    ⟪k,d.D u⟫_ℂ = ⟪p.state k,d.D u + p.U u⟫_ℂ +
      ⟪k,p.effective (Mass.heat a r u)⟫_ℂ := by
  have h := p.distort k u
  rw [← p.heat_test hd,inner_sub_left]
  rw [inner_add_right,inner_add_right k] at h
  rw [← add_sub_assoc, h, add_sub_cancel_right]

theorem split (hd : d.D = a.D) (k : UnitTorusL2) (u : UnitTorusDomain)
    (f l : UnitTorusL2) (Y : ℕ → UnitTorusL2) (j : ℕ) {t : ℝ} (ht : 0 < t)
    (he : d.D u + p.U u + (∑ i ∈ Finset.range j, Y i) + l =
      ((t⁻¹:ℝ):ℂ) • f) :
    t*(⟪k,d.D u⟫_ℂ).re + t*(⟪k,l⟫_ℂ).re =
      (⟪k,f⟫_ℂ).re - (∑ i ∈ Finset.range j, t*(⟪p.state k,Y i⟫_ℂ).re) +
      t*(⟪k,p.effective (Mass.heat a r u)⟫_ℂ).re +
      (⟪p.state k-k, f - (t:ℂ) • l⟫_ℂ).re := by
  have hx := congrArg (fun z => (⟪p.state k,z⟫_ℂ).re) he
  dsimp only at hx
  rw [inner_add_right,inner_add_right _ (_ + p.U _),inner_sum,
    inner_smul_right,Complex.add_re,Complex.add_re,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hx
  have h := congrArg (t * ·) hx
  dsimp only at h
  rw [← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul] at h
  rw [p.tested hd,Complex.add_re,inner_sub_left,inner_sub_right,inner_sub_right,
    inner_smul_right,inner_smul_right,← Finset.mul_sum]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  linarith only [h]

end Medium
end Critical.Shield.Alarm

