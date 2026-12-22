import Critical.AlarmFluxMixReadRms
import Critical.AlarmFluxMixSpatialCost
import Critical.AlarmFluxMixStep

/-! A common quantitative window for two heat kernels and their
sum. The far estimate is insensitive to the size of the rms bound. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}

def SecondSlot (ν : Measure (Space Ω)) (V : Space Ω → UnitTorusOperator) (x A : ℝ) :=
  ∀ p q, (∫ z, |envelopeAt (raw (Force.eighth x) ∘ V) id (Real.exp x) p q z|^2 ∂ν) ≤ A^2

structure Deck (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ)
    (x H b : ℝ) (V : Space Ω → UnitTorusOperator) : Prop where
  field : SymField V
  real : ∀ z f, unitTorusL2Conjugation (V z f) = V z (unitTorusL2Conjugation f)
  zero : ∀ p, (∫ z, evaluation (supply P) V x z p ∂supply P) = 0
  localize : HasTape W φ m v.p j (Real.exp x) H b (raw (Force.eighth x) ∘ V)

namespace Deck

theorem enlarge (h : Deck W φ v j x H b V) (hh : 0 ≤ H) (hk : H ≤ K) (hb : D ≤ b) :
    Deck W φ v j x K D V := by
  obtain ⟨F,hF,hl,hr⟩ := h.localize
  exact ⟨h.field,h.real,h.zero,F,hF,loose (hl.slower (Real.exp_pos _) hh hb) hk,hr⟩

theorem join (h : Deck W φ v j x H b V) (g : Deck W φ v j x H b U) :
    Deck W φ v j x (2*H) b (V+U) := by
  obtain ⟨F,hF,hl,hr⟩ := h.localize
  obtain ⟨G,hG,hk,hu⟩ := g.localize
  refine ⟨h.field.add g.field,?_,?_,fun u => F u + G u,hF.add hG,sum_local hl hk,?_⟩
  · intro z f
    simp only [Pi.add_apply,ContinuousLinearMap.add_apply,map_add,h.real,g.real]
  · intro p
    have he (z) : evaluation μ (V+U) x z p = evaluation μ V x z p + evaluation μ U x z p := by
      simp only [evaluation,unitHeat,center_add μ h.field g.field,inner_add_right]
    simp_rw [he]
    rw [integral_add (eval_int μ h.field.observed x p) (eval_int μ g.field.observed x p),
      h.zero,g.zero,zero_add]
  funext z
  simp only [Function.comp_apply,Pi.add_apply,raw_add]
  exact congrArg₂ (· + ·) (congrFun hr z) (congrFun hu z)

theorem read (h : Deck W φ v j x H b V) (ho : v.p.Origin W φ L B)
    (hj : j ≤ v.j) (hx : x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)))
    (hh : 0 ≤ H) (hd : 128*Real.pi ≤ D) (he : 12*(1+m.separation φ L B) ≤ D)
    (d : SpatialCost (b/2) K) :
    InRange μ V x (2*H*K) (2*H*K) D (b/(256*Real.pi)) :=
  read_column_tape (v := v) h.field.observed h.zero h.real hd hh le_rfl d le_rfl
    (hj.trans_lt v.inside) (pair_padding ho hj hx he) h.localize

theorem measurable (g : Deck W φ v j x H b V) :
    Measurable (joint (raw (Force.eighth x) ∘ V)) := by
  obtain ⟨F,hF,hl,hr⟩ := g.localize
  rw [hr]
  exact hF.comp (measurable_fst.prodMk
    ((m.data_measurable W φ v.p.i v.p.r j).comp measurable_snd))

theorem size (g : Deck W φ v j x H b V) (hh : 0 ≤ H) (hb : 0 < b)
    (z : Space Ω) (p l : UnitTorus) :
    |(raw (Force.eighth x) ∘ V) z (p,l)| ≤ H*(Real.exp x)⁻¹^6 := by
  obtain ⟨F,_,hl,hr⟩ := g.localize
  rw [hr]
  exact (hl.decay _ _ _).trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hb.le (div_nonneg dist_nonneg (Real.exp_pos x).le)))))

def rowConstant := Classical.choose read_rms

theorem rowConstant_pos : 0 < rowConstant := (Classical.choose_spec read_rms).1

theorem eval_cost {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {Q : Z → Y → ℂ} (h : Measurable (Function.uncurry Q))
    (hb : ∃ M, 0 ≤ M ∧ ∀ z p, ‖Q z p‖ ≤ M) (p : Y) :
    ∃ M, CBound (fun z => Q z p) M := by
  obtain ⟨M,hM,hu⟩ := hb
  exact ⟨M,h.comp (measurable_id.prodMk measurable_const),hM,fun z => hu z p⟩

theorem eval_row_eq {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {Q : Z → UnitTorusOperator} (h : Observable Q) (p : UnitTorus)
    (hz : (∫ z, evaluation ν Q x z p ∂ν) = 0)
    (hr : ∀ z f, unitTorusL2Conjugation (Q z f) = Q z (unitTorusL2Conjugation f))
    (z : Z) : evaluation ν Q x z p = readRow p ((raw (Force.eighth x) ∘ Q) z) -
        ∫ z, rawSlot x p (Q z) ∂ν :=
  (evaluation_raw h x p hz z).trans (congrArg (· - ∫ z, rawSlot x p (Q z) ∂ν)
    (readRow_raw x p (Q z) (hr z)).symm)

theorem generic {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {Q : Z → UnitTorusOperator} (h : Observable Q) (ha : 0 < A)
    (hz : ∀ p, (∫ z, evaluation ν Q x z p ∂ν) = 0)
    (hr : ∀ z f, unitTorusL2Conjugation (Q z f) = Q z (unitTorusL2Conjugation f))
    (hm : Measurable (joint (raw (Force.eighth x) ∘ Q)))
    (hb : ∀ z p l, |(raw (Force.eighth x) ∘ Q) z (p,l)| ≤ H)
    (hs : ∀ p q, (∫ z, |envelopeAt (raw (Force.eighth x) ∘ Q) id (Real.exp x) p q z|^2 ∂ν) ≤ A^2) :
    Rms ν Q x (rowConstant*A) := by
  intro p
  obtain ⟨M,he⟩ := eval_cost (h.eval_meas ν x) (h.eval_bound ν x) p
  have heq := eval_row_eq h p (hz p) hr
  exact (Classical.choose_spec read_rms).2 (ν := ν) (F := raw (Force.eighth x) ∘ Q)
    (X := fun z => evaluation ν Q x z p) (c := ∫ z, rawSlot x p (Q z) ∂ν)
    (Real.exp_pos x) ha hm hb hs p he (hz p) heq

theorem rms (g : Deck W φ v j x H b V) (hh : 0 ≤ H) (hb : 0 < b) (ha : 0 < A)
    (hs : SecondSlot (supply P) V x A) : Rms (supply P) V x (rowConstant*A) :=
  generic (ν := supply P) g.field.observed ha g.zero g.real g.measurable (g.size hh hb) hs

end Deck

end Critical.Shield.Alarm.OffBall.Source.Mark
