import PaperAlignment.PrefixMarkMoments

/-! An estimate at the outgoing endpoint whose only probabilistic
assumption is safety at the completed checks. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance postModeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

open Trajectory.FirstContact.Contact
local instance postModeSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

theorem last_jump_control (h : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (post : Post v.p v.j (decision v)) :
    let r := full v
    let x := decision v
    HeatBudget.Controlled (fun z => J r (v.j+1) x z - J r v.j x z) := by
  intro r x
  have h₁ := outgoing_J_control h post
  have h₂ := (controlJ (full v) h hmv (le_refl v.j) (at_decision v)).1
  obtain ⟨A,hA,ha⟩ := h₁.bound
  obtain ⟨B,hB,hb⟩ := h₂.bound
  refine ⟨fun g => (h₁.meas g).sub (h₂.meas g),⟨A+B,by positivity,fun z g =>
    (norm_sub_le _ _).trans ((add_le_add (ha z g) (hb z g)).trans_eq (add_mul _ _ _).symm)⟩,?_⟩
  intro z f g
  simp only [ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right]
  exact congrArg₂ (· - ·) (h₁.symm z f g) (h₂.symm z f g)


theorem outgoing_mode_int (h : v.p.Origin W φ L B) (post : Post v.p v.j (decision v)) :
    Integrable (fun z => Flux.pair unitVector unitVector
      (J (full v) (v.j+1) (decision v) z)) (supply P) := by
  let e := Flux.pair unitVector unitVector
  obtain ⟨C,hC,hb⟩ := (outgoing_J_control h post).bound
  refine (integrable_const (‖e‖*C)).mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact (Complex.continuous_re.measurable.comp
      ((innerSL ℂ unitVector).measurable.comp (outgoing_J_meas h post unitVector))).aestronglyMeasurable
  · exact (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_le_bound _ hC (hb z)) (norm_nonneg _))

theorem last_jump_slow (q : Seed.Plan β) :
    ∃ C N : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}, v.p.Origin W φ L B → MovingProbes m → N ≤ v.p.i.length →
    v.p.safe (supply P) v.j → Post v.p v.j (decision v) →
    let r := full v
    let j := v.j
    let x := r.logRadius (j+1)
    |meanJ r (j+1) x - meanJ r j x| ≤ C * billJ v.p.i.length := by
  obtain ⟨A,hA,hM⟩ := Mark.last_jump_moments q
  obtain ⟨D,hD,hh⟩ := mode_error
  obtain ⟨N₂,hm⟩ := eventually_atTop.1 (hM.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨D*A,max N₂ (2*N₃),by positivity,?_⟩
  intro Ω _ P W φ m L B scope v ho hmoves hlen hs post r j x
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hlen
  obtain ⟨hm',hlen'⟩ := hm _ hn₂
  have hπ := (hfit v.p.N (by linarith only [hn₃,ho.high]) v.p.i ho.start.low).patch v.p.r _ v.inside
  have hw : 0 < crossRadius v.p.r j := Real.sqrt_pos.mpr (v.p.r.pos _)
  let V := fun z => J r (j+1) x z - J r j x z
  have he : changeAt r j =
      fun z => ((crossRadius v.p.r j)^2)⁻¹ • raw (Force.eighth x) (V z) := by
    funext z
    unfold V
    rw [raw_sub,smul_sub,← show Real.exp x = crossRadius v.p.r j from decision_radius v]
    rfl
  have hvar := hm' (v:=v) ho rfl hs hπ post
  change Moments (supply P) id (changeAt r j) (crossRadius v.p.r j) v.p.i.length A (1/Real.sqrt v.p.i.length) at hvar
  rw [he] at hvar
  have hi := hh hw hlen' hA (by positivity : 0 ≤ 1/Real.sqrt v.p.i.length)
    (Force.eighth x) V (last_jump_control ho hmoves post) hvar
  obtain ⟨⟨a⟩,_,_⟩ := mode_moments (full v) ho (le_refl v.j)
  have b := outgoing_mode_int ho post
  change |(∫ z, Flux.pair unitVector unitVector (J r (j+1) x z) ∂supply P) -
    ∫ z, Flux.pair unitVector unitVector (J r j x z) ∂supply P| ≤ _
  rw [← integral_sub (show Integrable (fun z => Flux.pair unitVector unitVector
      (J r (j+1) x z)) (supply P) from b) (show Integrable (fun z => Flux.pair unitVector unitVector
      (J r j x z)) (supply P) from a.int (at_decision v))]
  simp_rw [← map_sub]
  exact hi


end Critical.Shield.Alarm.OffBall.Source.Mark
