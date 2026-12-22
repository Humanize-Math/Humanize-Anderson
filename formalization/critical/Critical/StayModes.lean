import Critical.RecordContour

/-! Spectral equations at the first contact in Appendix T.
The frame and the resolvent are obtained from the same random
Hamiltonian. The samplewise correctors need not be eigenvectors. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] (d : Modes.Sample Ω)

def contactEntry (η : ℝ) (f : UnitTorusL2) (x : Ω) : ℂ :=
  ⟪f,d.atDamping η x f⟫_ℂ

theorem contactMeasurable (η : ℝ) (f : UnitTorusL2) : Measurable (contactEntry d η f) := by
  have hc : Continuous (fun u : UnitTorusL2 => ⟪f,u⟫_ℂ) := continuous_const.inner continuous_id
  exact hc.measurable.comp ((d.atDamping_measurable η).apply_continuousLinearMap f)

theorem contactMode (x : Ω) (j : ℕ) (u : UnitTorusDomain) :
    ⟪d.basis x j, d.A x u⟫_ℂ = (d.energy x j : ℂ) * ⟪d.basis x j,(u:UnitTorusL2)⟫_ℂ := by
  have he := d.symmetric x ⟨d.basis x j,d.mem x j⟩ u
  rw [d.eig,inner_smul_left,Complex.conj_ofReal] at he
  exact he.symm

def waveError (S : ℝ) (x : Ω) (u : UnitTorusDomain) (ω : ℝ) : UnitTorusL2 :=
  (S:ℂ) • d.A x u - (ω:ℂ) • (u:UnitTorusL2)

theorem waveMode (S : ℝ) (x : Ω) (j : ℕ) (u : UnitTorusDomain) (ω : ℝ) :
    (((S*d.energy x j : ℝ) : ℂ) - (ω:ℂ)) * ⟪d.basis x j,(u:UnitTorusL2)⟫_ℂ =
      ⟪d.basis x j,waveError d S x u ω⟫_ℂ := by
  rw [waveError,inner_sub_right,inner_smul_right,inner_smul_right,contactMode,Complex.ofReal_mul]
  ring

theorem solutionMode (S : ℝ) (x : Ω) (j : ℕ) {η : ℝ} (hη : 0 < η) (f : UnitTorusL2) :
    (((S*d.energy x j : ℝ) : ℂ) - ((S*η:ℝ):ℂ)*Complex.I)*⟪d.basis x j,d.atDamping η x f⟫_ℂ =
      (S : ℂ)*⟪d.basis x j,f⟫_ℂ := by
  let u : UnitTorusDomain := ⟨d.atDamping η x f,(d.atDamping_spec η hη x).inDomain _⟩
  have he : d.A x u - (Complex.I*(η:ℂ)) • (u:UnitTorusL2) = f :=
    (d.atDamping_spec η hη x).apply_inverse _
  have hr := congrArg (fun v => ⟪d.basis x j,v⟫_ℂ) he
  dsimp only at hr
  rw [inner_sub_right,contactMode,inner_smul_right] at hr
  change _ * ⟪d.basis x j,(u:UnitTorusL2)⟫_ℂ = _
  rw [← hr,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

/-- The measured entry of the effective operator is taken under
positive damping. The only probabilistic comparison left here is
between the real law and that specific damped entry. -/
theorem contactExit {Q : ProbabilityMeasure Ω} {R : Ω → UnitTorusOperator}
    {f : UnitTorusL2} (hf : RealProbe f) (J : Finset (Grid 4))
    {S η G T C₁ C₂ δ : ℝ} (p : Ω → J → UnitTorusDomain) (ω : Ω → J → ℝ)
    (hS : 0 < S) (hη : 0 < η) (hG : 0 < G)
    (hT : 0 < T) (hJ : ∀ k ∉ J, T ≤ 1 + frequency k) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hg : ∀ᵐ x ∂(Q : Measure Ω), ∀ k, 2*G ≤ |ω x k|)
    (hE : ∀ k : J, Integrable (fun x => ‖torusOperatorMode 1 k - (p x k:UnitTorusL2)‖^2)
      (Q : Measure Ω) ∧ (∫ x, ‖torusOperatorMode 1 k - (p x k:UnitTorusL2)‖^2 ∂(Q : Measure Ω)) ≤ C₁)
    (hD : ∀ k : J, Integrable (fun x => ‖waveError d S x (p x k) (ω x k)‖^2)
      (Q : Measure Ω) ∧ (∫ x, ‖waveError d S x (p x k) (ω x k)‖^2 ∂(Q : Measure Ω)) ≤ C₂)
    (hc : |M Q (realEntry R f) - M Q (contactEntry d η f)| +
      ((2*(2*(weight f/T^8)^2 + 2*(weight f^2*C₁)) +
       2*(weight f^2*C₂)/G^2)/η + S/G*‖f‖^2) < δ) :
    ResidualExit Q R f δ := by
  refine ResidualExit.of_waves hf J (fun x k => (p x k:UnitTorusL2))
    (fun x k => waveError d S x (p x k) (ω x k)) hS hη hG hT hJ hC₁ hC₂
    MeasurableSet.empty (contactMeasurable d η f).aemeasurable ?_ ?_ ?_ ?_
  · simpa only [Set.compl_empty,setIntegral_univ,integrableOn_univ] using hE
  · simpa only [Set.compl_empty,setIntegral_univ,integrableOn_univ] using hD
  · filter_upwards [hg] with x hx
    exact ⟨fun h => h.elim,fun _ => ⟨d.basis x,fun j => S*d.energy x j,
      d.atDamping η x f,ω x,rfl,hx,fun k j => waveMode d S x j _ _,
      fun j => solutionMode d S x j hη f⟩⟩
  · simpa only [measureReal_empty,add_zero] using hc

end Critical.Trajectory.FirstContact
