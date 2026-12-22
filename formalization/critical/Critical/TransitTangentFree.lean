import Critical.TransitLensCost
import Critical.MeterAffine
import Critical.SeedPrincipal

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentFreeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


def lift : UnitTorusL2 →ₗ[ℂ] UnitTorusDomain :=
  free.G.toLinearMap.codRestrict _ free.inv.inDomain

theorem lift_apply (f : UnitTorusL2) : (lift f : UnitTorusL2) = free.G f := rfl
theorem lift_free (f : UnitTorusL2) : free.D (lift f) = f := free.inv.apply_inverse f

theorem lift_repr (f : UnitTorusL2) : torusFreeGenerator 1 (lift f) = f := by
  rw [← show bareDomainOperator 1 = torusFreeGenerator 1 by simp [bareDomainOperator],
    ← free_eq,lift_free]

def principal (a : Kinetic) : Operator :=
  (a.D.comp lift).mkContinuous 2 (by
    intro f
    have hh := a.near (lift f)
    have ht := norm_sub_norm_le (a.D (lift f)) (torusFreeGenerator 1 (lift f))
    rw [lift_repr] at hh ht
    rw [LinearMap.comp_apply]
    linarith only [hh,ht,norm_nonneg f])

def jet (v : Trajectory.Body) : Operator :=
  ((kineticJet v).comp lift).mkContinuous (4*‖Trajectory.Body.kinetic v‖)
    (fun f => (kineticJet_bound v (lift f)).trans_eq (by rw [lift_repr]))

theorem principal_apply (a : Kinetic) (f : UnitTorusL2) :
    principal a f = a.D (lift f) := rfl

theorem normalized {A : Hamiltonian} {R D : Operator} (hi : IsDomainInverse A R)
    (hf : ∀ f, D f = A (lift f)) : IsUnit D ∧ R = free.G * Ring.inverse D := by
  have he (f) : R (D f) = free.G f := by
    rw [hf]
    exact hi.inverse_apply _
  have hu : IsUnit D := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    constructor
    · intro u v huv
      have hh : lift u = lift v :=
        Subtype.ext ((he u).symm.trans ((congrArg R huv).trans (he v)))
      exact (lift_free u).symm.trans ((congrArg free.D hh).trans (lift_free v))
    · intro f
      let u : UnitTorusDomain := ⟨R f,hi.inDomain f⟩
      refine ⟨free.D u,?_⟩
      rw [hf]
      exact (congrArg A (Subtype.ext (free.inv.inverse_apply u))).trans (hi.apply_inverse f)
  refine ⟨hu,?_⟩
  have h : R * D = free.G := ContinuousLinearMap.ext he
  rw [← h,mul_assoc,Ring.mul_inverse_cancel D hu,mul_one]

private theorem adjust {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    (1-freeHeatSymbol (t/2) x * freeHeatSymbol (t/2) x) *
      (x+correctionSymbol t x) = x := by
  have he : freeHeatSymbol (t/2) x * freeHeatSymbol (t/2) x = freeHeatSymbol t x := by
    rw [freeHeatSymbol,freeHeatSymbol,← Real.exp_add,show -(t/2)*x + -(t/2)*x = -t*x by ring]
  have hc := cutoffGreenSymbol_mul_correctionSymbol ht hx
  rw [he,show 1-freeHeatSymbol t x = cutoffGreenSymbol t x*x by
    rw [cutoffGreenSymbol,div_mul_cancel₀ _ hx.ne'],mul_comm _ x, mul_assoc,
    mul_add, hc, cutoffGreenSymbol,div_mul_cancel₀ _ hx.ne']
  ring

theorem cancel (a : RealAxis.HeatSymbol) (s : ℝ) (u : UnitTorusDomain) :
    (1 - a.halfHeat s * a.halfHeat s : Operator) (a.screened s a.D u) = a.D u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
    map_sub,lp.coeFn_sub,Pi.sub_apply,halfHeat,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,regularized_repr,D_repr,← mul_assoc,← one_sub_mul,
    ← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    ← Complex.ofReal_mul,adjust (time_pos _) (a.pos k)]

variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (d : Contact Y β)

theorem heat_unit : IsUnit (1 - d.P*d.P : Operator) := by
  let U := (1 - d.P*d.P : Operator)
  have he (u) : U (d.a.screened d.s d.a.D u) = d.b.ref.D u := by
    rw [d.principal]
    exact cancel _ _ _
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro f g h
    let x (v) : UnitTorusDomain := ⟨d.a.shortGreen d.s v,d.frozen_free.inDomain _⟩
    have hx (v) : d.b.ref.D (x v) = U v :=
      (he (x v)).symm.trans (congrArg U (d.frozen_free.apply_inverse _))
    have hg : x f = x g := Subtype.ext ((d.b.ref.inv.inverse_apply _).symm.trans
      ((congrArg d.b.ref.G ((hx f).trans (h.trans (hx g).symm))).trans
        (d.b.ref.inv.inverse_apply _)))
    exact (d.frozen_free.apply_inverse f).symm.trans
      ((congrArg (d.a.screened d.s d.a.D) hg).trans (d.frozen_free.apply_inverse _))
  · intro f
    let u : UnitTorusDomain := ⟨d.b.ref.G f,d.b.ref.inv.inDomain _⟩
    exact ⟨d.a.screened d.s d.a.D u,(he u).trans (d.b.ref.inv.apply_inverse f)⟩

end Critical.Shield.Method.Vary.Lens
