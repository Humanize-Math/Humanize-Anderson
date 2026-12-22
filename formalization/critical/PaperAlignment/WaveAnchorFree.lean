import PaperAlignment.CommonPowerPairs
import Critical.ContactQuarterGap

/-! The zero-potential comparison preserves the physical principal
matrix and both measurement matrices. Its measured inverse supplies
the entire deterministic contribution, including the first-order term. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorFreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
local instance waveAnchorFreeVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

def vacantSample (y : Contact (Space Ω) β) : Modes.Sample (Space Ω) where
  ref := y.b.ref
  V _ := 0
  meas _ := measurable_const
  symm _ _ _ := by simp

theorem vacantSample_eq (y : Contact (Space Ω) β) (z : Space Ω) :
    (vacantSample y).A z = y.a.D := by
  ext u : 1
  rw [Modes.Sample.apply]
  simp only [vacantSample,y.principal,ContinuousLinearMap.zero_apply,add_zero]

def vacant (y : Contact (Space Ω) β) (hb : β ≤ 1) : Contact (Space Ω) β where
  s := y.s
  b := vacantSample y
  a := y.a
  principal := y.principal
  pos := y.pos
  gap z u := by
    rw [vacantSample_eq]
    have hu := mul_le_mul_of_nonneg_left (Contact.free_gap y.a y.s u) y.positive.le
    change y.S*(y.S⁻¹*_) ≤ _ at hu
    rw [← mul_assoc,mul_inv_cancel₀ y.positive.ne',one_mul] at hu
    exact (mul_le_of_le_one_left (sq_nonneg _) hb).trans hu

variable (hb : β ≤ 1)

def vacantRef (p : Reference y) (hb : β ≤ 1) : Reference (vacant y hb) :=
  ⟨p.G,p.cube,p.near⟩

theorem vacant_G (y : Contact (Space Ω) β) (hb : β ≤ 1) (z : Space Ω) :
    (vacant y hb).G z = y.a.shortGreen y.s := by
  let a := vacant y hb
  have hh : a.G z - a.a.shortGreen a.s = a.a.shortGreen a.s * a.field z * a.a.shortGreen a.s :=
    Contact.screened_expansion a.frozen_free (a.inverse z) (a.screened_add z)
  have he : a.field z = 0 := by
    change -(0 : UnitTorusOperator) + 0 * a.G z * 0 = 0
    simp
  rw [he,mul_zero,zero_mul,sub_eq_zero] at hh
  exact hh

theorem vacant_native (hv : v.heat = y.a) (z : Space Ω) :
    (vacantRef v hb).R z = K₀ :=
  (physical_inverse _ (show (vacantRef v hb).heat = (vacant y hb).a from hv) z).trans
    (vacant_G y hb z)

theorem vacant_cross (hv : v.heat = y.a) (z : Space Ω) :
    let A := v.R z - K₀
    let B := (vacantRef p hb).R z
    (p.R z - v.R z) - (B - K₀) =
      p.R z * marker p * A + A * marker p * B + p.R z * marker p * A * marker p * B := by
  refine operator_cross (v.R z) K₀ (marker p) (p.R z) ((vacantRef p hb).R z) ?_ ?_
  · rw [marker,←hv]
    exact (p.inverse_difference v z).symm
  have he := (vacantRef v hb).inverse_difference (vacantRef p hb) z
  rw [vacant_native v hb hv] at he
  change K₀ - _ = K₀ * (p.heat.L y.s - v.heat.L y.s) * _ at he
  rw [hv,← neg_sub (y.a.L y.s) (p.heat.L y.s),mul_neg,neg_mul] at he
  unfold marker
  exact neg_injective (by rw [←he,neg_sub])

theorem vacant_formula (hv : v.heat = y.a) (z : Space Ω) (u : Pair) :
    let V := y.field z
    let leg' := marked (vacantRef p hb) z
    spread p v z u - spread (vacantRef p hb) (vacantRef v hb) z u = ((y.S^3:ℝ):ℂ)*
      (trialKernel (marked p z) (plain y) V u + trialKernel (plain y) leg' V u +
      trialKernel (marked p z) leg' V u) := by
  have hh := vacant_cross p v hb hv z
  have hv' : v.R z - K₀ = K₀ * y.field z * K₀ := by
    rw [physical_inverse v hv]
    exact Contact.screened_expansion y.frozen_free (y.inverse z) (y.screened_add z)
  dsimp only at hh ⊢
  rw [spread,spread,p.changed_difference v,(vacantRef p hb).changed_difference,
    vacant_native v hb hv]
  change ((y.S^3:ℝ):ℂ)*⟪fullLeg y u.1,(p.R z - v.R z) (fullLeg y u.2)⟫_ℂ -
    ((y.S^3:ℝ):ℂ)*⟪fullLeg y u.1,((vacantRef p hb).R z - K₀) (fullLeg y u.2)⟫_ℂ = _
  rw [←mul_sub,←inner_sub_right,←ContinuousLinearMap.sub_apply,hh,hv']
  have he : marked (vacantRef p hb) z =
      fun x => K₀ (marker p ((vacantRef p hb).R z (fullLeg y x))) := rfl
  rw [he]
  simp only [trialKernel,plain,marked,fullLeg,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,y.a.sym_short,marker_sym,measured_sym]

end Critical.Shield.Reset.Comparison
end
