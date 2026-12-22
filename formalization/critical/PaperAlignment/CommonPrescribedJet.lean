import PaperAlignment.CommonPrescribedSensor
open scoped Topology

/-! The inverse is differentiated in graph coordinates while the
chosen screening matrix stays fixed.  The kinetic term is allowed
to be of order two. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedJetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {Z : Type} [MeasurableSpace Z] {s δ σ : ℝ} {Gₐ : KineticMatrix}
  {hₐ : matrixCube Gₐ (1/8)} (y : Exposure Z hₐ s δ) (z : Z)
local notation "a₀" => matrixHeat Gₐ hₐ

def graph := Annular.denominator (Lens.principal y.bare.ref) ((a₀).L s) (y.bare.V z)

theorem graph_rule :
    IsUnit (y.graph z) ∧ y.resolved z = free.G * Ring.inverse (y.graph z) := by
  apply Lens.normalized (y.inverse z)
  intro f
  rw [graph,Annular.denominator,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply,principal_apply,screened_apply,Sample.apply,add_assoc]
  rfl

def liftR : UnitTorusL2 →ₗ[ℂ] UnitTorusDomain :=
  (y.resolved z).toLinearMap.codRestrict _ (y.inverse z).inDomain

def insertion (v : State) : Operator := Lens.jet v * Ring.inverse (y.graph z)

theorem insertion_apply (v : State) (f : UnitTorusL2) :
    y.insertion z v f = kineticJet v (y.liftR z f) := by
  have he : Lens.lift (Ring.inverse (y.graph z) f) = y.liftR z f := by
    apply Subtype.ext
    change free.G (Ring.inverse (y.graph z) f) = y.resolved z f
    rw [(y.graph_rule z).2]
    rfl
  change kineticJet v (Lens.lift (Ring.inverse (y.graph z) f)) = _
  rw [he]

def motion (v : State) (D : Operator) : Operator :=
  -(y.resolved z * (y.insertion z v + D * y.resolved z))

theorem motion_pairing (v : State) (D : Operator) (f g : UnitTorusL2) :
    ⟪y.motion z v D f,g⟫_ℂ =
      -⟪kineticJet v (y.liftR z f) + D (y.resolved z f),y.resolved z g⟫_ℂ := by
  rw [motion,ContinuousLinearMap.neg_apply,inner_neg_left,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply,y.insertion_apply]
  exact congrArg Neg.neg ((a₀).sym_screen s y.bare y.resolved y.inverse z _ _)

private theorem inverse_along {p : ℝ → Operator} {D : Operator} {t : ℝ}
    (hu : IsUnit (p t)) (h : HasDerivAt p D t) :
    HasDerivAt (fun r => Ring.inverse (p r))
      (-(Ring.inverse (p t) * D * Ring.inverse (p t))) t := by
  obtain ⟨b,hb⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) b
  rw [hb] at hi
  rw [← hb,Ring.inverse_unit]
  exact hi.comp_hasDerivAt t h

variable (p : ℝ → Exposure Z hₐ s δ) {v : State} {D : Operator} {t : ℝ}

theorem resolved_direction
    (hk : HasDerivAt (fun r => Lens.principal (p r).bare.ref) (Lens.jet v) t)
    (hd : HasDerivAt (fun r => (p r).bare.V z) D t) :
    HasDerivAt (fun r => (p r).resolved z) ((p t).motion z v D) t := by
  have hg : HasDerivAt (fun r => (p r).graph z) (Lens.jet v + D * free.G) t :=
    hk.add ((hd.add_const ((a₀).L s)).mul_const free.G)
  have he := (inverse_along ((p t).graph_rule z).1 hg).const_mul free.G
  simp_rw [fun r => ((p r).graph_rule z).2]
  simpa only [motion,insertion,((p t).graph_rule z).2,mul_neg,add_mul,mul_assoc] using he

theorem detector_direction (f : UnitTorusL2) (hs : 0 < σ)
    (hk : HasDerivAt (fun r => Lens.principal (p r).bare.ref) (Lens.jet v) t)
    (hd : HasDerivAt (fun r => (p r).bare.V z) D t) :
    HasDerivAt (fun r => (p r).detector σ f z)
      (fderiv ℝ (reading hₐ s σ f) ((p t).resolved z) ((p t).motion z v D)) t := by
  simp_rw [fun r => (p r).applies hs f z]
  have hz := (((p t).read_smooth hs f z).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t
    (resolved_direction z p hk hd)
  exact hz


/-- The order-two perturbation is affine in the ten kinetic entries. -/
theorem affine_principal (x v : State) (u : ℝ)
    (h : matrixCube (G x) (1/8)) (hu : matrixCube (G (x+u • v)) (1/8)) :
    Lens.principal (matrixKinetic (G (x+u • v)) hu) =
      Lens.principal (matrixKinetic (G x) h) + u • Lens.jet v := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    Lens.principal_apply,Lens.principal_apply,← sub_eq_iff_eq_add',← Complex.coe_smul]
  change _ = (u:ℂ) • kineticJet v (Lens.lift f)
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_sub,map_smul,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,
    matrixKinetic_repr,matrixKinetic_repr,kineticJet_repr,← sub_mul,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_sub,← Complex.ofReal_mul]
  congr 2
  simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [G,Matrix.of_apply,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem principal_direction {x : State}
    (hk : ∀ᶠ u in 𝓝 (0:ℝ), ∃ h : matrixCube (G (x+u • v)) (1/8),
      (p u).bare.ref.D = (matrixKinetic (G (x+u • v)) h).D) :
    HasDerivAt (fun r => Lens.principal (p r).bare.ref) (Lens.jet v) 0 := by
  obtain ⟨h,_⟩ : ∃ h : matrixCube (G x) (1/8),
      (p 0).bare.ref.D = (matrixKinetic (G x) h).D := by
    simpa only [zero_smul,add_zero] using hk.self_of_nhds
  have he : HasDerivAt (fun r : ℝ => Lens.principal (matrixKinetic (G x) h) + r • Lens.jet v)
      (Lens.jet v) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (Lens.jet v)).const_add
      (Lens.principal (matrixKinetic (G x) h)))
  apply he.congr_of_eventuallyEq
  filter_upwards [hk] with r hr
  obtain ⟨hr,hh⟩ := hr
  rw [← affine_principal x v r h hr]
  ext f : 1
  rw [Lens.principal_apply,hh,Lens.principal_apply]

theorem detector_along (f : UnitTorusL2) (hs : 0 < σ) {x : State}
    (hk : ∀ᶠ u in 𝓝 (0:ℝ), ∃ h : matrixCube (G (x+u • v)) (1/8),
      (p u).bare.ref.D = (matrixKinetic (G (x+u • v)) h).D)
    (hd : HasDerivAt (fun r => (p r).bare.V z) D 0) :
    HasDerivAt (fun r => (p r).detector σ f z)
      (fderiv ℝ (reading hₐ s σ f) ((p 0).resolved z) ((p 0).motion z v D)) 0 :=
  detector_direction z p f hs (principal_direction p hk) hd

#print axioms detector_along

#print axioms motion_pairing
#print axioms detector_direction
end Critical.Shield.Prescribed.Exposure
