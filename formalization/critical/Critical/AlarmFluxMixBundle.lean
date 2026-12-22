import Critical.AlarmFluxMixTapes

/-! A common tape with uniform constants for the four physical
operators that enter the derivative of the mixed covariance. -/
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

theorem bundle_bound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B : ℝ) :
    ∃ H b D c N : ℝ, 0 ≤ H ∧ 0 < b ∧ 0 ≤ D ∧ 0 < c ∧
      ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s},
      v.p.Origin W φ L B → N ≤ v.p.i.length → ∀ {j}, j ≤ v.j →
      ∀ {x : ℝ}, x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) →
      Base W φ v j x H b ∧ Link (Gaussian.link v.p.a x) (Real.exp x) D c := by
  obtain ⟨H,b,N,hH,hb,hb₀⟩ := lift_heat W φ m h L B
  obtain ⟨D,c,hd,hc,hl⟩ := Gaussian.link_bound
  obtain ⟨A,a,hA,ha,h₁⟩ := local_flow hc hb hd hH
  obtain ⟨E,e,hE,he,h₂⟩ := local_mixed hc hb hd hH
  obtain ⟨M,hm⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  let K := max H (max A E)
  let d := min b (min a e)
  refine ⟨K,d,D,c,max N (2*M),le_max_of_le_left hH,lt_min hb (lt_min ha he),hd,hc,?_⟩
  intro s v ho hn j hj x hx
  obtain ⟨hf,hg⟩ := hb₀ ho (le_of_max_le_left hn) hj hx
  obtain ⟨u,t⟩ := originals ho hmv hj hx
  have hN : M ≤ v.p.N := by linarith only [le_of_max_le_right hn,ho.high]
  have hw := ((full v).interval hx).2
  have hj' := hj.trans_lt v.inside
  have hw' : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact hw.trans (v.p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hw)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hm v.p.N hN v.p.i ho.start.low).patch v.p.r _ hj')
  obtain ⟨G,hG,_,hs⟩ := ho.reference j
  have hlink : Link (Gaussian.link v.p.a x) (Real.exp x) D c := by rw [hs]; exact hl hG x hw' hπ
  have hr (f) : unitTorusL2Conjugation (connector v.p.a x f) =
      connector v.p.a x (unitTorusL2Conjugation f) := by
    rw [hs]; exact Force.connector_real hG x f
  have hy := m.data_measurable W φ v.p.i v.p.r j
  have hd₁ : H ≤ K := le_max_left _ _
  have hd₂ : d ≤ b := min_le_left _ _
  have ha₁ : A ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have ha₂ : d ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have he₁ : E ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have he₂ : d ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨(u.deck hf).enlarge hH hd₁ hd₂, (t.deck hg).enlarge hH hd₁ hd₂,?_,?_⟩,hlink⟩
  · obtain ⟨F,hF,hFl,hFe⟩ := hf
    have hu : Replay (m.data W φ v.p.i v.p.r j) ((full v).velocity j x) :=
      u.square v.p.a x hr hy
    refine hu.deck ⟨_,?meas,loose
      ((h₁ (Real.exp_pos _) hlink hFl).slower (Real.exp_pos _) hA ha₂) ha₁,?_⟩
    case meas => exact triple_measurable hF _
    funext z
    exact (velocity_pair v.p.a x _ (u.field.sym z) (u.real z)).trans
      (congrArg (Source.triple _) (congrFun hFe z))
  obtain ⟨F,hF,hFl,hFe⟩ := hf
  obtain ⟨G',hG',hGl,hGe⟩ := hg
  have hu : Replay (m.data W φ v.p.i v.p.r j) (pulseField v j x) := u.cross t v.p.a x hr hy
  refine hu.deck ⟨_,?meas,loose
    ((h₂ (Real.exp_pos _) hlink hFl hGl).slower (Real.exp_pos _) hE he₂) he₁,?_⟩
  case meas => exact cross_measurable hF hG' _
  funext z
  have heq := Mark.mixed_eq v.p.a x _ _ (u.field.sym z) (u.real z) (t.field.sym z) (t.real z) 1
  rw [one_smul,one_smul] at heq
  exact heq.trans (congrArg₂ (mixedSlot _) (congrFun hFe z) (congrFun hGe z))

end Critical.Shield.Alarm.OffBall.Source.Mark

