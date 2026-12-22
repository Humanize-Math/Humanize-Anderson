import Critical.AlarmFluxMixWindow
import Critical.AlarmFluxMixJumpRead

/-! Conditional on earlier sites only, price the ordinary and
marked contributions to one paired column at an insertion. -/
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
local notation "τ" => Scan.Track.logRadius (full v)

theorem eval_int {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {V : Z → UnitTorusOperator} (h : Observable V) (x : ℝ) (p : UnitTorus) :
    Integrable (fun z => evaluation ν V x z p) ν := by
  obtain ⟨D,_,hd⟩ := h.eval_bound ν x
  exact (integrable_const D).mono'
    ((h.eval_meas ν x).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (.of_forall fun z => hd z p)

theorem paired_first {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {V V' U U' : Z → UnitTorusOperator} {A B s : ℝ}
    (h : SymField V) (g : SymField U) (h' : SymField V') (g' : SymField U')
    (p : UnitTorus) (hs : |s| ≤ 1)
    (ha : (∫ z, ‖evaluation ν V x z p-evaluation ν V' x z p‖ ∂ν) ≤ A)
    (hb : (radiusTime x)⁻¹*(∫ z, ‖evaluation ν U x z p-evaluation ν U' x z p‖ ∂ν) ≤ B) :
    (∫ z, ‖evaluation ν (twist V U x s) x z p -
      evaluation ν (twist V' U' x s) x z p‖ ∂ν) ≤ A+B := by
  have i₁ := ((eval_int ν h.observed x p).sub (eval_int ν h'.observed x p)).norm
  have i₂ := ((eval_int ν g.observed x p).sub (eval_int ν g'.observed x p)).norm
  have i₃ := ((eval_int ν (h.twisted g x s).observed x p).sub
    (eval_int ν (h'.twisted g' x s).observed x p)).norm
  refine (integral_mono i₃ (i₁.add (i₂.const_mul (radiusTime x)⁻¹)) ?_).trans ?_
  · intro z
    simp only [Pi.sub_apply,Pi.add_apply,twist_eval ν h g,twist_eval ν h' g']
    rw [add_sub_add_comm,← smul_sub,← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (inv_nonneg.mpr (Mass.pos _).le)]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hs) le_rfl
  simp only [Pi.add_apply,Pi.sub_apply] at i₁ i₂ ⊢
  rw [integral_add i₁ (i₂.const_mul _),integral_const_mul]
  exact add_le_add ha hb

theorem pair_padding (ho : v.p.Origin W φ L B) (hj : j ≤ v.j)
    (hx : x ∈ Icc (τ j) (τ (j+1))) {D : ℝ} (hd : 12*(1+m.separation φ L B) ≤ D) :
    Real.exp x + m.padding φ v.p.i v.p.r j ≤ D*Real.exp x/12 := by
  have hj' := hj.trans_lt v.inside
  have hw := ((full v).interval hx).1
  have hs := m.separation_pos φ L B
  have h₁ : Real.sqrt (v.p.r.t (j+1)) ≤ 2*Real.exp x := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow]
    refine (v.p.r.drift _ hj').2.trans ?_
    exact mul_le_mul (by linarith only [q.setup.small]) hw (v.p.r.pos _).le (by norm_num)
  have he : 2*(m.cellRadius v.p.r 1 j + m.padding φ v.p.i v.p.r j) ≤
      m.separation φ L B * 1 * Real.sqrt (v.p.r.t (j+1)) := by
    obtain ⟨_,hb⟩ := ho.born
    generalize v.p = p at *
    obtain ⟨N,i,_,_,_,_,r,_,st,_,_,_,rfl⟩ := hb
    exact m.separation_bound φ i r st.hl st.hb le_rfl j hj'
  linarith only [he,m.cellRadius_pos v.p.r zero_lt_one j,mul_le_mul_of_nonneg_left h₁ hs.le,
    mul_le_mul_of_nonneg_right hd (Real.exp_pos x).le]

theorem paired_step (a : PairWindow W φ m L B) (ho : v.p.Origin W φ L B)
    (hj : j < v.j) {D α η η' F E b d : ℝ}
    (hn : a.N ≤ v.p.i.length)
    (hD : 128*Real.pi ≤ D) (hD' : 12*(1+m.separation φ L B) ≤ D) (hα : α ≤ a.rate)
    (hs : ColumnStep μ ((full v).field (j+1) (τ (j+1))) ((full v).field j (τ (j+1)))
      (τ (j+1)) F E d b η)
    (ht : ∀ p : UnitTorus, let x := τ (j+1)
      (radiusTime x)⁻¹ *
        (∫ z, ‖evaluation μ (J (full v) (j+1) x) x z p -
          evaluation μ (J (full v) j x) x z p‖ ∂μ) ≤ η' / (Real.exp x)^2)
    {s : ℝ} (hu : |s| ≤ 1) :
    let x := τ (j+1)
    ColumnStep μ (pairedField v (j+1) x s) (pairedField v j x s) x a.K a.E D α (η+η') := by
  intro x
  have hin := (full v).incoming hj
  have hout := (full v).outgoing hj
  refine ⟨a.mix ho hn hj.le hin hD hα (pair_padding ho hj.le hin hD') hu,
    a.mix ho hn hj hout hD hα (pair_padding ho hj hout hD') hu,?_⟩
  intro p
  obtain ⟨h,g⟩ := sym_fields (full v) ho hj hout
  obtain ⟨h',g'⟩ := sym_fields (full v) ho hj.le hin
  rw [add_div]
  exact paired_first μ h g h' g' p hu (hs.small p) (ht p)

end Critical.Shield.Alarm.OffBall.Source.Mark

