import Critical.JointHighAnchored

/-! The free and retained linear terms use exactly the same two
vectors as the nonlinear delayed observation. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Classical
open scoped ComplexConjugate

private theorem raw_value (b : Look Ω m) (n : ℕ)
    (e : Endpoint) (h : ¬ b.Late) :
    ∀ᵐ y ∂(volume : Measure UnitTorus),
      b.translated n e y =
        (((Real.exp b.x)⁻¹*e.window (Real.exp_pos b.x) n (y-b.u):ℝ):ℂ) := by
  let f := e.window (Real.exp_pos b.x) n
  let U := (((Real.exp b.x)⁻¹:ℝ):ℂ) • unitCoarseTestL2 f
  have hh : ∀ᵐ y ∂(volume : Measure UnitTorus), U y = (((Real.exp b.x)⁻¹*f y:ℝ):ℂ) := by
    filter_upwards [Lp.coeFn_smul (((Real.exp b.x)⁻¹:ℝ):ℂ) (unitCoarseTestL2 f),
      unitCoarseTestL2_ae_coe f] with x hx hf
    rw [show U x = _ from hx,Pi.smul_apply,hf,Complex.ofReal_mul]
    rfl
  have hp : MeasurePreserving (fun y : UnitTorus => y-b.u) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-b.u))
  rw [translated_initial _ _ _ h]
  filter_upwards [torusTranslationIsometry_coe b.u U,hp.quasiMeasurePreserving.ae hh]
    with y hy h
  exact hy.trans h

theorem raw_pair (b : Look Ω m) (n : ℕ)
    (e k : Endpoint) (h : ¬ b.Late) (s ε : ℝ) (Y : FieldSample) :
    let F := b.translated n e
    let G := b.translated n k
    radiusTime b.x * Flux.pair F G (torusMultiplication (rawPotential s ε Y)) =
      Alarm.rawTest (coupling s ε) (e.window (Real.exp_pos b.x) n * k.window (Real.exp_pos b.x) n)
        (Record.Point.translateField (-b.u) Y) := by
  intro F G
  have hr (u v : UnitTorusL2) :
      (⟪u,v⟫_ℂ).re = ∫ y, (⟪u y,v y⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (𝕜 := ℂ) (L2.integrable_inner u v)).symm
  rw [Flux.pair_apply,hr,Alarm.rawTest]
  conv_rhs => rw [← integral_sub_right_eq_self _ b.u]
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [raw_value b n e h,raw_value b n k h,torusMultiplication_coe
    (rawPotential s ε Y) G] with y hy hz ht
  change F y = _ at hy
  change G y = _ at hz
  rw [ht,hy,hz,RCLike.inner_apply]
  let a := e.window (Real.exp_pos b.x) n (y-b.u)
  let c := k.window (Real.exp_pos b.x) n (y-b.u)
  change radiusTime b.x * ((((coupling s ε * (Y y).re:ℝ):ℂ) * (((Real.exp b.x)⁻¹*c:ℝ):ℂ)) *
    conj (((Real.exp b.x)⁻¹*a:ℝ):ℂ)).re = coupling s ε * (a*c*(Y (y-b.u- -b.u)).re)
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,
    sub_neg_eq_add,sub_add_cancel,show radiusTime b.x = (Real.exp b.x)^2 from rfl]
  have hw := (Real.exp_pos b.x)
  field_simp
  ring



def rawOperator (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b : Look Ω m) (z : Space Ω) :=
  torusMultiplication (rawPotential b.a.i.strength b.a.i.ε
    (Resampling.field φ (Seed.copy W 0) b.a.i z))

def fromCut (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b : Look Ω m) (F G : UnitTorusL2) (z : Space Ω) :=
  if b.Late then centeredKernelStatistic (supply P)
    (fun ω => radiusTime b.x*Flux.pair F G (b.field ω)) z
  else radiusTime b.x*Flux.pair F G (b.rawOperator W φ z)

theorem family_eq (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : ℕ → Look Ω m) (f g : ℕ → Endpoint) (n i : ℕ)
    (z : Space Ω) :
    family W φ v f g n z i = (v n).fromCut W φ ((v n).translated n (f i))
      ((v n).translated n (g i)) z := by
  by_cases h : (v n).Late
  · rw [family,if_pos h,heatFamily,translated_late _ _ _ h,translated_late _ _ _ h,
      fromCut,if_pos h,centered]
    congr 2
    funext y
    rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,
      ← Complex.ofReal_mul,Complex.re_ofReal_mul,← sq]
    rfl
  · rw [family,if_neg h,fromCut,if_neg h,rawOperator,raw_pair _ _ _ _ h]
    rfl

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (d : RareWeightedProbeFamily)

theorem difference (j R Q i k : ℕ) :
    ∀ᶠ n in atTop, ∀ z : Space Ω,
    let b := v n
    let F := b.input j z (d.asLp R i)
    let G := b.input j z (d.asLp Q k)
    a.delta d (j,R,Q,i,k) n z = radiusTime b.x * Flux.pair F G (b.atDelay j z) -
      b.fromCut W φ F G z := by
  filter_upwards [a.inputs d j R i,a.inputs d j Q k] with n hn hm
  intro z b F G
  have he : a.left d (Alarm.index (j,R,Q,i,k)) = a.endpoint d j R i := by
    rw [left,fromIndex_index]
  have hg : a.right d (Alarm.index (j,R,Q,i,k)) = a.endpoint d j Q k := by
    rw [right,fromIndex_index]
  rw [delta,statistic,family_eq,he,hg,← hn z,← hm z]
  rfl

end Journey
end PointCut.Look
end Critical.Shield.Method
