import Critical.AlarmFluxCut

/-! The projection on the raw branch is the true translated
Gaussian potential tested against the same physical pair. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set Mass
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3400
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {b : Visit (law P : Measure (Space Ω)) scope} {j : ℕ} {u x y : ℝ}

namespace Flux


theorem vector_zero (b : Visit (law P : Measure (Space Ω)) scope) (n : ℕ) (e : Endpoint) :
    vector b n e (show (0:ℝ) ≤ 0 from le_rfl) =
      torusTranslationIsometry b.site.z (((b.radius⁻¹:ℝ):ℂ) •
        unitCoarseTestL2 (e.window b.radius_pos n)) := by
  rw [vector,← unitCoarseTestL2_residualHeatTest]
  simp [unitCoarseResidualHeatTest]

private theorem raw_value (b : Visit (law P : Measure (Space Ω)) scope) (n : ℕ)
    (e : Endpoint) :
    ∀ᵐ y ∂(volume : Measure UnitTorus),
      vector b n e (show (0:ℝ) ≤ 0 from le_rfl) y =
        ((b.radius⁻¹*e.window b.radius_pos n (y-b.site.z):ℝ):ℂ) := by
  let f := e.window b.radius_pos n
  let U := ((b.radius⁻¹:ℝ):ℂ) • unitCoarseTestL2 f
  have hh : ∀ᵐ y ∂(volume : Measure UnitTorus), U y = ((b.radius⁻¹*f y:ℝ):ℂ) := by
    filter_upwards [Lp.coeFn_smul ((b.radius⁻¹:ℝ):ℂ) (unitCoarseTestL2 f),
      unitCoarseTestL2_ae_coe f] with x hx hf
    rw [show U x = _ from hx,Pi.smul_apply,hf,Complex.ofReal_mul]
    rfl
  have hp : MeasurePreserving (fun y : UnitTorus => y-b.site.z) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-b.site.z))
  rw [vector_zero]
  filter_upwards [torusTranslationIsometry_coe b.site.z U,hp.quasiMeasurePreserving.ae hh]
    with y hy h
  exact hy.trans h

theorem raw_pair (b : Visit (law P : Measure (Space Ω)) scope) (n : ℕ)
    (e k : Endpoint) (s ε : ℝ) (Y : FieldSample) :
    let F := vector b n e (show (0:ℝ) ≤ 0 from le_rfl)
    let G := vector b n k (show (0:ℝ) ≤ 0 from le_rfl)
    b.time * pair F G (torusMultiplication (rawPotential s ε Y)) =
      rawTest (coupling s ε) (e.window b.radius_pos n * k.window b.radius_pos n)
        (Record.Point.translateField (-b.site.z) Y) := by
  intro F G
  have hr (u v : UnitTorusL2) :
      (⟪u,v⟫_ℂ).re = ∫ y, (⟪u y,v y⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (𝕜 := ℂ) (L2.integrable_inner u v)).symm
  rw [pair_apply,hr,rawTest]
  conv_rhs => rw [← integral_sub_right_eq_self _ b.site.z]
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [raw_value b n e,raw_value b n k,torusMultiplication_coe
    (rawPotential s ε Y) G] with y hy hz ht
  change F y = _ at hy
  change G y = _ at hz
  rw [ht,hy,hz,RCLike.inner_apply]
  let a := e.window b.radius_pos n (y-b.site.z)
  let c := k.window b.radius_pos n (y-b.site.z)
  change b.time * ((((coupling s ε * (Y y).re:ℝ):ℂ) * ((b.radius⁻¹*c:ℝ):ℂ)) *
    conj ((b.radius⁻¹*a:ℝ):ℂ)).re = coupling s ε * (a*c*(Y (y-b.site.z- -b.site.z)).re)
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,
    sub_neg_eq_add,sub_add_cancel,show b.time = b.radius^2 from
      (Real.sq_sqrt (b.p.r.pos _).le).symm]
  have hw := b.radius_pos
  field_simp
  ring

theorem raw_difference (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop)
    (t : Timing v) (a : RareWeightedProbeFamily) {α : ℝ} (ha : 0 < α)
    (hα : α ≤ 1/4) (d R Q i k : ℕ) :
    let r := early t a ha hα
    ∀ᶠ n in atTop, ∀ ω : Space Ω,
      let F := input (v n) d ha ω (a.asLp R i)
      let G := input (v n) d ha ω (a.asLp Q k)
      let I := (v n).p.i
      difference v a ha (siteRaw W φ v r.left r.right) (d,R,Q,i,k) n ω =
        (v n).time * pair F G ((v n).effAt d ω) -
          (v n).time * pair F G (torusMultiplication (rawPotential I.strength I.ε
            (Resampling.field φ (Seed.copy W 0) I ω))) := by
  intro r
  let hs (n : ℕ) : 0 ≤ (0:ℝ) := le_rfl
  have he (n : ℕ) : r.spent n = (0:ℝ)/(v n).time := (zero_div _).symm
  filter_upwards [inputs hr hl r hs he d R i,
    inputs hr hl r hs he d Q k] with n hF hG
  intro ω F G I
  change ⟪(v n).observedAt d ha ω (a.asLp R i),a.asLp Q k⟫_ℝ -
    siteRaw W φ v r.left r.right n ω (index (d,R,Q,i,k)) = _
  rw [tested (hr n)]
  congr 1
  have h₁ : F = vector (v n) n (r.left (index (d,R,Q,i,k))) (hs n) := by
    rw [Schedule.left,fromIndex_index]
    exact hF ω
  have h₂ : G = vector (v n) n (r.right (index (d,R,Q,i,k))) (hs n) := by
    rw [Schedule.right,fromIndex_index]
    exact hG ω
  rw [h₁,h₂,raw_pair]
  rfl

end Flux
end Critical.Shield.Alarm

