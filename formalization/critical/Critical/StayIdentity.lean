import Critical.Effective

/-! Appendix T, scalar lift. Eliminate the screened unknown on the
common domain. The resulting identity compares the two damped
resolvents directly and avoids an auxiliary inverse involving Q. -/
noncomputable section
namespace Critical.RealAxis
open FixedMass PAM4D Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

def heatDamp (B : Hamiltonian) (P : Op) (c : ℂ) : Hamiltonian :=
  B - c • (P * P).toLinearMap.comp UnitTorusDomain.subtype

namespace HeatData
variable {z : Sample} {s : ℝ} (h : HeatData z s)

include h in
/-- For v in the domain, set u = R F v. Then v = W H v + P u
and B u = P H v. This also applies if B is singular. -/
theorem eliminate (v : UnitTorusDomain) :
    ∃ u : UnitTorusDomain, (v:UnitTorusL2) = z.W (z.H v) + z.P (u:UnitTorusL2) ∧
      z.B u = z.P (z.H v) := by
  have hw (x : UnitTorusL2) : z.W (h.d.F s x) = z.P x := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [h.W_repr,HeatSymbol.F,torusFourierMultiplier_repr,h.P_repr,← mul_assoc,
      ← Complex.ofReal_mul,HeatSymbol.bridge,
      mul_div_cancel₀ _ (cutoffGreenSymbol_pos (HeatSymbol.time_pos _) (h.d.pos k)).ne']
  have hf (x : UnitTorusL2) : h.d.F s (z.W x) = z.P x := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [HeatSymbol.F,torusFourierMultiplier_repr,h.W_repr,h.P_repr,← mul_assoc,
      ← Complex.ofReal_mul,HeatSymbol.bridge,
      div_mul_cancel₀ _ (cutoffGreenSymbol_pos (HeatSymbol.time_pos _) (h.d.pos k)).ne']
  have hl (x : UnitTorusL2) : h.d.F s (z.P x) = h.d.L s x := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [HeatSymbol.F,torusFourierMultiplier_repr,h.P_repr,HeatSymbol.L,
      torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_mul,HeatSymbol.bridge_mul]
  let u : UnitTorusDomain := ⟨h.R (h.d.F s v),h.screen.inDomain _⟩
  have h₀ : z.H v = h.d.screened s h.d.D v - h.d.F s (u:UnitTorusL2) := by
    rw [h.effective,ContinuousLinearMap.sub_apply,map_sub,hw,hl,HeatSymbol.screened_apply]
    change _ = _ - h.d.F s (h.R (h.d.F s v))
    abel
  have h₁ : (v:UnitTorusL2) = z.W (z.H v) + z.P (u:UnitTorusL2) := by
    rw [h₀,map_sub,h.inverse.inverse_apply,hw,sub_add_cancel]
  have h₂ : z.B u + h.d.L s u = h.d.F s v := h.screen.apply_inverse _
  refine ⟨u,h₁,?_⟩
  rw [h₁,map_add,hf,hl] at h₂
  exact add_right_cancel h₂

include h in
theorem damped_identity {X Y : Op} {c : ℂ}
    (hx : IsDomainInverse (heatDamp z.B z.P c) X) (hy : IsDomainInverse (damp z.H c) Y) :
    Y - z.P * X * z.P = (1 + c • (z.P * X * z.P)) * z.W * (1 + c • Y) := by
  apply ContinuousLinearMap.ext
  intro f
  let v : UnitTorusDomain := ⟨Y f,hy.inDomain _⟩
  obtain ⟨u,he,hb⟩ := h.eliminate v
  have hv : z.H v = f + c • Y f :=
    sub_eq_iff_eq_add.mp (show z.H v - c • Y f = f from hy.apply_inverse f)
  rw [hv] at he hb
  let a := z.W (f + c • Y f)
  change Y f = a + z.P u at he
  have hh : heatDamp z.B z.P c u = z.P f + c • z.P a := by
    change z.B u - c • z.P (z.P u) = _
    rw [hb,map_add,map_smul,he,map_add,smul_add,← add_assoc,add_sub_cancel_right]
  have hu := hx.inverse_apply u
  rw [hh,map_add,map_smul] at hu
  change Y f - z.P (X (z.P f)) = a + c • z.P (X (z.P a))
  exact (sub_eq_iff_eq_add).mpr (by
    calc
      Y f = a + z.P u := he
      _ = a + z.P (X (z.P f) + c • X (z.P a)) := congrArg (fun x => a + z.P x) hu.symm
      _ = _ := by rw [map_add,map_smul]; abel)

end HeatData
end Critical.RealAxis
