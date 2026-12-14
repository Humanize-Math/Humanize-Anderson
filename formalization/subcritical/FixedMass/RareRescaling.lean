import FixedMass.RareMarkedTest

/-! Exact spatial rescaling of the physical free operators for the rare
weak equation on expanding tori. -/

open PAM4D
open scoped BigOperators ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

def rareTorusRescaling (L : ℝ) [Fact (0 < L)] : UnitTorusL2 ≃ₗᵢ[ℂ] PhysicalTorusL2 L :=
  (torusOperatorFourierBasis 1).repr.trans (torusOperatorFourierBasis L).repr.symm

theorem rareTorusRescaling_repr (L : ℝ) [Fact (0 < L)] (f : UnitTorusL2) :
    (torusOperatorFourierBasis L).repr (rareTorusRescaling L f) = (torusOperatorFourierBasis 1).repr f := by
  change (torusOperatorFourierBasis L).repr ((torusOperatorFourierBasis L).repr.symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem squareSum_periodicFrequency_scale (L : ℝ) [Fact (0 < L)] (k : Grid 4) :
    squareSum (periodicFrequency L k) = squareSum (periodicFrequency 1 k) / L ^ 2 := by
  have hL : 0 < L := Fact.out
  unfold squareSum
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [periodicFrequency,gridPoint,div_one]
  field_simp [hL.ne']

def rareMassiveTorusFrequency (L m : ℝ) (k : Grid 4) : ℝ :=
  m + squareSum (periodicFrequency L k)

theorem rareMassiveTorusFrequency_pos {L m : ℝ} (hm : 0 < m) (k : Grid 4) :
    0 < rareMassiveTorusFrequency L m k := add_pos_of_pos_of_nonneg hm (squareSum_nonneg _)

theorem rareMassiveTorusFrequency_scale (L m : ℝ) [Fact (0 < L)] (k : Grid 4) :
    rareMassiveTorusFrequency L (m / L ^ 2) k = massiveFrequency m k / L ^ 2 := by
  dsimp only [rareMassiveTorusFrequency,massiveFrequency]
  rw [squareSum_periodicFrequency_scale,add_div]

def rareTorusMassive (L m : ℝ) [Fact (0 < L)] : torusFreeDomain L →ₗ[ℂ] PhysicalTorusL2 L :=
  torusFreeGenerator L + (m - 1 : ℂ) • (torusFreeDomain L).subtype

def rareRescaledDomain (L m : ℝ) [Fact (0 < L)] (hm : 0 < m) (f : UnitTorusDomain) :
    torusFreeDomain L :=
  torusFreeResolventDomain (L := L) ((m / L ^ 2 : ℝ) : ℂ)
    (by simpa only [Complex.ofReal_re] using div_pos hm (sq_pos_of_pos (Fact.out : 0 < L)))
    ((((L ^ 2)⁻¹ : ℝ) : ℂ) • rareTorusRescaling L (bareDomainOperator m f))

theorem rareRescaledDomain_coe (L m : ℝ) [Fact (0 < L)] (hm : 0 < m) (f : UnitTorusDomain) :
    (rareRescaledDomain L m hm f : PhysicalTorusL2 L) = rareTorusRescaling L (f : UnitTorusL2) := by
  have hL : 0 < L := Fact.out
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  change (torusOperatorFourierBasis L).repr
    (torusFreeResolvent (L := L) ((m / L ^ 2 : ℝ) : ℂ) _
      ((((L ^ 2)⁻¹ : ℝ) : ℂ) • rareTorusRescaling L (bareDomainOperator m f))) k = _
  simp only [torusFreeResolvent_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    rareTorusRescaling_repr,bareDomainOperator_repr]
  have hSym : torusFreeResolventSymbol L ((m / L ^ 2 : ℝ) : ℂ) k =
      ((massiveFrequency m k / L ^ 2 : ℝ) : ℂ)⁻¹ := by
    change (((m / L ^ 2 : ℝ) : ℂ) + (squareSum (periodicFrequency L k) : ℂ))⁻¹ = _
    rw [← Complex.ofReal_add]
    exact congrArg (fun x : ℝ => (x : ℂ)⁻¹) (rareMassiveTorusFrequency_scale L m k)
  rw [hSym,← mul_assoc,← mul_assoc,← Complex.ofReal_inv,← Complex.ofReal_mul,← Complex.ofReal_mul]
  have hx : massiveFrequency m k ≠ 0 := (massiveFrequency_pos hm k).ne'
  rw [show (L ^ 2)⁻¹ * (massiveFrequency m k / L ^ 2)⁻¹ * massiveFrequency m k = 1 by
    field_simp [hL.ne',hx],Complex.ofReal_one,one_mul]

/-- In the spatial chart the rescaled free generator has mass (m/L^2). -/
theorem rareTorusMassive_rareRescaledDomain (L m : ℝ) [Fact (0 < L)] (hm : 0 < m) (f : UnitTorusDomain) :
    rareTorusMassive L (m / L ^ 2) (rareRescaledDomain L m hm f) =
      (((L ^ 2)⁻¹ : ℝ) : ℂ) • rareTorusRescaling L (bareDomainOperator m f) := by
  exact torusFreeGenerator_resolvent (L := L) _ _ _

def rareTorusCorrection (L m τ : ℝ) [Fact (0 < L)] (hm : 0 < m) (hτ : 0 < τ) :
    PhysicalTorusOperator L :=
  torusFourierMultiplier (L := L) (fun k => (correctionSymbol τ (rareMassiveTorusFrequency L m k) : ℂ))
    (inv_nonneg.mpr hτ.le) (fun k => by
      rw [Complex.norm_real,Real.norm_of_nonneg (correctionSymbol_pos hτ (rareMassiveTorusFrequency_pos hm k)).le]
      exact correctionSymbol_le_inv_time hτ (rareMassiveTorusFrequency_pos hm k))

theorem rareTorusCorrection_rescale (L : ℝ) [Fact (0 < L)] {m τ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (f : UnitTorusL2) :
    rareTorusCorrection L (m / L ^ 2) (L ^ 2 * τ)
      (div_pos hm (sq_pos_of_pos (Fact.out : 0 < L))) (mul_pos (sq_pos_of_pos (Fact.out : 0 < L)) hτ)
      (rareTorusRescaling L f) =
      (((L ^ 2)⁻¹ : ℝ) : ℂ) • rareTorusRescaling L (freeCorrection m τ hm hτ f) := by
  have hL : 0 < L := Fact.out
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  simp only [rareTorusCorrection,torusFourierMultiplier_repr,rareTorusRescaling_repr,map_smul,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,freeCorrection_repr,← mul_assoc,← Complex.ofReal_mul]
  rw [rareMassiveTorusFrequency_scale]
  congr 2
  unfold correctionSymbol
  rw [show L ^ 2 * τ * (massiveFrequency m k / L ^ 2) = τ * massiveFrequency m k by
    field_simp [hL.ne']
    ring]
  ring

theorem rareTorusHeat_rescale (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 0 ≤ s) (f : UnitTorusL2) :
    torusFourierHeat (L := L) (L ^ 2 * s) (mul_nonneg (sq_nonneg L) hs) (rareTorusRescaling L f) =
      rareTorusRescaling L (torusFourierHeat (L := 1) s hs f) := by
  have hL : 0 < L := Fact.out
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  simp only [torusFourierHeat_repr,rareTorusRescaling_repr,torusHeatSymbol,squareSum_periodicFrequency_scale L k]
  congr 2
  push_cast
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp [hLc]
  ring

def rareTransportOperator (L : ℝ) [Fact (0 < L)] (U : UnitTorusOperator) : PhysicalTorusOperator L :=
  (rareTorusRescaling L).toLinearIsometry.toContinuousLinearMap.comp
    (U.comp (rareTorusRescaling L).symm.toLinearIsometry.toContinuousLinearMap)

theorem rareTransportOperator_apply (L : ℝ) [Fact (0 < L)] (U : UnitTorusOperator) (f : UnitTorusL2) :
    rareTransportOperator L U (rareTorusRescaling L f) = rareTorusRescaling L (U f) := by
  change rareTorusRescaling L (U ((rareTorusRescaling L).symm (rareTorusRescaling L f))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- Transport the exact physical screened equation into the expanding
torus chart. The cutoff time rescales by (L^2) and the mass and
multiplication term by (L^{-2}). -/
theorem rareRescaled_screened_equation (L : ℝ) [Fact (0 < L)] {m τ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (U : UnitTorusOperator) (u : UnitTorusDomain) (f : UnitTorusL2)
    (hEq : screenedOperator m τ hm hτ U u = f) :
    let c : ℂ := ((L ^ 2)⁻¹ : ℝ)
    let v := rareRescaledDomain L m hm u
    let A := rareTorusCorrection L (m / L ^ 2) (L ^ 2 * τ)
      (div_pos hm (sq_pos_of_pos (Fact.out : 0 < L))) (mul_pos (sq_pos_of_pos (Fact.out : 0 < L)) hτ)
    rareTorusMassive L (m / L ^ 2) v + A v - c • rareTransportOperator L U v =
      c • rareTorusRescaling L f := by
  intro c v A
  have hV : (v : PhysicalTorusL2 L) = rareTorusRescaling L (u : UnitTorusL2) := rareRescaledDomain_coe L m hm u
  have hA : A v = c • rareTorusRescaling L (freeCorrection m τ hm hτ u) := by
    rw [hV]
    exact rareTorusCorrection_rescale L hm hτ (u : UnitTorusL2)
  change bareDomainOperator m u + freeCorrection m τ hm hτ u - U u = f at hEq
  rw [rareTorusMassive_rareRescaledDomain,hA,hV,rareTransportOperator_apply,← smul_add,← smul_sub,
    ← map_add,← map_sub,hEq]

end FixedMass
