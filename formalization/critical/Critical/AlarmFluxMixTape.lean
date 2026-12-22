import Critical.AlarmFluxMixRow

/-! A real column can be read from its local heat kernel. The tape
is only used for spatial separation, so before and after laws may
be read from distinct prefixes. -/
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

theorem read_column_tape {V : Space Ω → UnitTorusOperator}
    (h : Observable V) (hc : ∀ p, (∫ z, evaluation μ V x z p ∂μ) = 0)
    (hv : ∀ z f, unitTorusL2Conjugation (V z f) = V z (unitTorusL2Conjugation f))
    {D C H K b α : ℝ} (hd : 128*Real.pi ≤ D) (hh : 0 ≤ H) (hk : 2*H*C ≤ K)
    (d : SpatialCost (b/2) C) (hα : α ≤ b/(256*Real.pi))
    (hj : j < v.p.r.k)
    (hp : Real.exp x + m.padding φ v.p.i v.p.r j ≤ D*Real.exp x/12)
    (hs : HasTape W φ m v.p j (Real.exp x) H b (raw (Force.eighth x) ∘ V)) :
    ColumnMix μ (evaluation μ V x) (K/(Real.exp x)^2) (2*H*C/(Real.exp x)^2) D α (Real.exp x) := by
  obtain ⟨F,hF,hl,hr⟩ := hs
  let c (p) := ∫ z, rawSlot x p (V z) ∂μ
  let f (p : UnitTorus) (u : Tape j) := readRow p (F u) - c p
  let Q := m.data W φ v.p.i v.p.r j
  have he (z p) : rawSlot x p (V z) = readRow p (F (Q z)) := by
    rw [← readRow_raw _ _ _ (hv z)]
    exact congrArg (readRow p) (congrFun hr z)
  have he' : evaluation μ V x = fun z p => f p (Q z) := by
    funext z p
    rw [evaluation_raw h x p (hc p),he]
  have hw := Real.exp_pos x
  have hD : 0 < D := (by positivity : 0 < 128*Real.pi).trans_le hd
  have hK : 0 ≤ K := (mul_nonneg (by positivity : 0 ≤ 2*H) d.bound).trans hk
  rw [he']
  refine column_mix W φ v.p.i m v.p.r j hj hw hD hp f
    (fun p => (readRow_measurable hF p).sub measurable_const) (by positivity) ?_ ?_ ?_
  · intro p u
    have hu : ‖c p‖ ≤ H*C/(Real.exp x)^2 := by
      refine (norm_integral_le_of_norm_le (integrable_const (H*C/(Real.exp x)^2))
        (.of_forall fun z => ?_)).trans_eq (by simp)
      rw [he]
      exact local_row d hw hh hl p _
    refine (norm_sub_le _ _).trans ((add_le_add (local_row d hw hh hl p u) hu).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hk]) (sq_nonneg _)
  · rw [he'] at hc
    exact hc
  intro p R hR u v hv
  unfold f
  rw [sub_sub_sub_cancel_right]
  exact local_row_gap d hw hh hl p ((le_div_iff₀ (by positivity : 0 < 32*Real.pi)).mpr
    (by linarith only [hR,mul_le_mul_of_nonneg_right hd hw.le])) hα u v hv

def twist {Z : Type} (V U : Z → UnitTorusOperator) (x : ℝ) (s : ℝ) : Z → UnitTorusOperator :=
  s • V + (radiusTime x)⁻¹ • U

theorem twisted_tape {V U : Space Ω → UnitTorusOperator}
    {H b : ℝ}
    (hf : HasTape W φ m v.p j (Real.exp x) H b (raw (Force.eighth x) ∘ V))
    (hg : HasTape W φ m v.p j (Real.exp x) H b
      (fun z => (radiusTime x)⁻¹ • raw (Force.eighth x) (U z)))
    {s : ℝ} (hs : |s| ≤ 1) :
    HasTape W φ m v.p j (Real.exp x) (2*H) b (raw (Force.eighth x) ∘ twist V U x s) := by
  obtain ⟨F,hF,hl,hr⟩ := hf
  obtain ⟨G,hG,hk,hu⟩ := hg
  have ht : Source.Local (fun z => s • F z) (Real.exp x) H b := by
    constructor
    · intro z p q
      rw [ContinuousMap.smul_apply,smul_eq_mul,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hl.decay _ _ _)
    intro R hR p u v he y z hy hz
    rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hl.near R hR p u v he y z hy hz)
  refine ⟨_,(measurable_const.mul hF).add hG,sum_local ht hk,?_⟩
  funext z
  change raw _ (s • V z + (radiusTime x)⁻¹ • U z) = _
  rw [raw_add,raw_smul,raw_smul]
  exact congrArg₂ (· + ·) (congrArg (s • ·) (congrFun hr z)) (congrFun hu z)

end Critical.Shield.Alarm.OffBall.Source.Mark

