import Critical.MeterSensorProjection
import Critical.TransitFixedFilter

/-! When a trial domain is compressed, the full-space maximizer stays
the same if one compensates the reference change in its input.
The energy deficit can only decrease. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout VaryMatrix
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance meterSensorTransferInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {a b : RealAxis.HeatSymbol} {A : Hamiltonian}
    {t ε δ : ℝ} {S : Set UnitTorus} {p q : UnitTorusL2} {v : UnitTorusDomain}

private theorem sensor_deficit
    (hs : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (hv : op a A t v = p) (u : UnitTorusDomain) :
    trial a A t p v - trial a A t p u = energy a A t (u-v) := by
  have hh : ⟪op a A t u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),op a A t v⟫_ℂ := by
    rw [op_apply,op_apply,inner_add_left,inner_add_right,hs]
    congr 1
    unfold Screen.corr
    exact a.sym_L _ _ _
  rw [energy_eq,map_sub,Submodule.coe_sub,inner_sub_left,inner_sub_right,
    inner_sub_right,hh,hv,Complex.sub_re,Complex.sub_re,Complex.sub_re,
    ← inner_conj_symm (u:UnitTorusL2) p,Complex.conj_re]
  rw [trial_eq,trial_eq,hv]
  ring

theorem Ritz.transfer_sensor (h : Ritz a A t ε S Set.univ p)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower b (Screen.form A) t δ)
    (hab : Frozen.Above b a)
    (hs : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (ha : op a A t v = p) (hb : op b A t v = q) :
    Ritz b A t ε S Set.univ q := by
  intro u _ hu
  have hn : 0 ≤ energy b A t (u-v) :=
    (mul_nonneg (div_nonneg hd.le ht.le) (sq_nonneg _)).trans (hg _)
  have he (f) : energy b A t f ≤ energy a A t f := hab.level ht (Screen.form A) f
  have hv : trial b A t q v ≤ trial a A t p v := by
    have hc := he v
    rw [energy_eq,energy_eq,ha,hb] at hc
    rw [trial_eq,trial_eq,ha,hb]
    linarith only [hc]
  have hu' := sensor_deficit hs hb u
  obtain ⟨u',hu',hf⟩ := h v (.of_forall fun _ h => (h (Set.mem_univ _)).elim)
    (by linarith only [hv,hu',hn,hu])
  refine ⟨u',hu',?_⟩
  linarith only [sensor_deficit hs hb u,sensor_deficit hs hb u',sensor_deficit hs ha u',
    hn,hf,he (u'-v)]

end Critical.Shield.Local
